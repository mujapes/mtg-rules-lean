import CR.Canon
import CR.LayerStore

namespace CR.CanonPTStore
open CR CR.Gm CR.GameValid CR.GameValidAll CR.UNowPT

/-- A live stored P/T row enters the canonical pass independently of the target's types (208.3a). -/
theorem live_pt_store_row (ptab : Nat → List PAb) (k a b : Int) (id time : Nat) (expiry : Int)
    (g : Game) (hmem : [(id : Int), k, a, b, (time : Int), expiry] ∈ g.ext ptTag)
    (hactive : expiry < 0 ∨ expiry = (g.cleanups : Int)) :
    ∃ row ∈ pRows ptab (erase g),
      row.layer = subOf k ∧ row.tgt = (id : Int) ∧
      (∀ view, row.alive view = true ∧ row.hits view id = true ∧
        ∀ pt, row.f view pt = kOp k a b pt) := by
  let row : PRow :=
    ⟨subOf k, (id : Int), time, false, true, fun _ => true, fun _ _ => false,
      fun _ => kOp k a b, none⟩
  have hstore : storeRow g.cleanups [(id : Int), k, a, b, (time : Int), expiry] = some row := by
    rcases hactive with h | h <;> simp [storeRow, row, h]
  refine ⟨row, ?_, rfl, rfl, ?_⟩
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨_, hmem, hstore⟩
  · intro view
    simp [row, PRow.hits]

/-- 208.3a: a resolved effect creates its row even if its target is a noncreature permanent.
    The same row can be decoded from any later state while retained and unexpired. -/
theorem pt_effect_creates_pass_row (ptab : Nat → List PAb) (k : Int) (t : Game → Nat)
    (a b : Game → Int) (eot : Bool) (g : Game) :
    let effect := LayerStore.rowE (LayerStore.mkRow k t a b eot)
    ∃ row ∈ pRows ptab (erase (effect.run g)),
      row.layer = subOf k ∧ row.tgt = (t g : Int) ∧
      (∀ view, row.alive view = true ∧ row.hits view (t g) = true ∧
        ∀ pt, row.f view pt = kOp k (a g) (b g) pt) := by
  dsimp only
  have hext := LayerStore.rowE_ext (LayerStore.mkRow k t a b eot) g
  apply live_pt_store_row ptab k (a g) (b g) (t g) g.fresh (if eot then (g.cleanups : Int) else -1)
  · rw [show ((LayerStore.rowE (LayerStore.mkRow k t a b eot)).run g).ext ptTag =
      g.ext ptTag ++ [LayerStore.mkRow k t a b eot g] from hext.1]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rw [hext.2.2.1]
    cases eot <;> simp

/-- 208.3a: the canonical reader suppresses a noncreature permanent's P/T even when the
    layer-7 pass contains the newly created effect. Its row is still available to the pass. -/
theorem crun_pt_effect_on_noncreature (R : Rules) (ctr cpy dest tgt legal) (X : GameValidStack.RCtx)
    (active : Bool) (inputs : List FIn) (base ptab tf) (s : FC) (k : Int)
    (a b : Game → Int) (eot : Bool) (g : Game) (o : GO) (hb : onBf o = true) :
    let t := fun (_ : Game) => o.p.id
    let g' := (LayerStore.rowE (LayerStore.mkRow k t a b eot)).run g
    ((uAll g'.tbase base ptab (erase g') (eraseO o)) o.p.id).1.ty.cre = false →
      (Canon.crun R ctr cpy dest tgt legal X active inputs base ptab tf s).cc.c.ps.s.pt g' o = (0, 0) ∧
      ∃ row ∈ pRows ptab (erase g'), row.layer = subOf k ∧ row.tgt = (o.p.id : Int) := by
  dsimp only
  intro hc
  constructor
  · rw [Canon.crun_pt]
    simp only [ptA, hb, hc, Bool.not_false, Bool.and_self, Bool.true_or, ite_true]
  · obtain ⟨row, hm, hl, ht, _⟩ :=
      pt_effect_creates_pass_row ptab k (fun _ => o.p.id) a b eot g
    exact ⟨row, hm, hl, ht⟩

/-- When the same object is a creature in a later pass and the row is still live, decoding it
produces the original operation at its sublayer. Other rows remain free to modify the result. -/
theorem retained_pt_effect_when_creature (ptab : Nat → List PAb) (k a b : Int)
    (id time : Nat) (expiry : Int) (g : Game) (view : LayerMap.M PV)
    (hmem : [(id : Int), k, a, b, (time : Int), expiry] ∈ g.ext ptTag)
    (hactive : expiry < 0 ∨ expiry = (g.cleanups : Int))
    (hcreature : (view id).1.ty.cre = true) :
    ∃ row ∈ pRows ptab (erase g), row.layer = subOf k ∧
      readPT (row.g view id) = kOp k a b (view id).2.pt := by
  obtain ⟨row, hm, hl, _, hf⟩ := live_pt_store_row ptab k a b id time expiry g hmem hactive
  obtain ⟨ha, ht, hop⟩ := hf view
  exact ⟨row, hm, hl, by simp [PRow.g, readPT, ha, ht, hop, hcreature]⟩

end CR.CanonPTStore

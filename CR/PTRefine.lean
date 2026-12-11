import CR.PTLock
/-!
# 613.6 refinement: single-layer abilities are not affected by locking

`PTLock.ptK` locks each static ability's effects at the first sublayer where it applies (613.6);
`PTLayered.ptL` asks every ability again in each sublayer. For abilities whose effects all lie
in ONE layer (as most P/T abilities do: "+1/+1", "base 0/1", ...) locking can change nothing.

THEOREM ptK_eq_ptL: under `SingleLayer sab`, the locked rule equals the unlocked staged rule.
-/
namespace CR.PTRefine
open CR CR.Gm CR.PTStatic CR.PTLayered CR.PTLock

/-- every static ability yields effects in one fixed layer, whatever the view and source -/
def SingleLayer (sab : Nat → List Sab) : Prop :=
  ∀ n, ∀ s ∈ sab n, ∃ Ls : Layer, ∀ V src, ∀ e ∈ s V src, e.2.1 = Ls

theorem withPT_objs (E : Game) (r : GO → Int × Int) : (withPT E r).objs = E.objs.map (srcAt r) := rfl

/-- whatever firstHit returns, some view produced it -/
theorem firstHit_layer (E : Game) (s : Sab) (src : GO) (Ls : Layer)
    (hs : ∀ V src, ∀ e ∈ s V src, e.2.1 = Ls) :
    ∀ rs, ∀ e ∈ firstHit E s src rs, e.2.1 = Ls
  | [] => by simp [firstHit]
  | (L, r) :: rs => by
    intro e he
    simp only [firstHit] at he
    split at he
    · exact hs _ _ e he
    · exact firstHit_layer E s src Ls hs rs e he

theorem filter_nil_of_layer (l : List (Nat × Layer × (Int × Int → Int × Int))) (Ls L : Layer)
    (h : ∀ e ∈ l, e.2.1 = Ls) (hne : Ls ≠ L) : l.filter (·.2.1 == L) = [] := by
  rw [List.filter_eq_nil_iff]; intro e he; rw [h e he]; simpa using hne

/-- key lemma: at the last listed sublayer L (not listed earlier), the locked output restricted
to L is the current view's output restricted to L -/
theorem firstHit_filter (E : Game) (s : Sab) (src : GO) (Ls : Layer)
    (hs : ∀ V src, ∀ e ∈ s V src, e.2.1 = Ls) (L : Layer) (r : GO → Int × Int) :
    ∀ pre : List (Layer × (GO → Int × Int)), (∀ p ∈ pre, p.1 ≠ L) →
      (firstHit E s src (pre ++ [(L, r)])).filter (·.2.1 == L)
        = (s (withPT E r) (srcAt r src)).filter (·.2.1 == L) := by
  by_cases hL : Ls = L
  · subst hL
    intro pre
    induction pre with
    | nil =>
      intro _
      simp only [List.nil_append, firstHit]
      split
      · rfl
      · rename_i hany
        rw [List.filter_nil, eq_comm, List.filter_eq_nil_iff]
        intro e he hb
        exact hany (List.any_eq_true.mpr ⟨e, he, hb⟩)
    | cons p pre ih =>
      intro hp
      obtain ⟨L', r'⟩ := p
      have hL' : L' ≠ Ls := hp _ (List.mem_cons_self ..)
      have hno : (s (withPT E r') (srcAt r' src)).any (·.2.1 == L') = false := by
        rw [List.any_eq_false]; intro e he; rw [hs _ _ e he]; simpa using (Ne.symm hL')
      simp only [List.cons_append, firstHit, hno]
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  · intro pre _
    rw [filter_nil_of_layer _ Ls L (firstHit_layer E s src Ls hs _) hL,
        filter_nil_of_layer _ Ls L (hs _ _) hL]

theorem fm_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- the ability instances (Gm.abNow, the one layer pass) do not depend on the P/T a sublayer view writes -/
def PTBlindW (sab : Nat → List Sab) : Prop :=
  ∀ (E : Game) (r : GO → Int × Int) (src : GO), abNow sab (withPT E r) (srcAt r src).p = abNow sab E src.p

theorem lockedEffs_eq (sab : Nat → List Sab) (h : SingleLayer sab) (hw : PTBlindW sab) (E : Game) (L : Layer)
    (r : GO → Int × Int) (pre : List (Layer × (GO → Int × Int))) (hpre : ∀ p ∈ pre, p.1 ≠ L) :
    lockedEffs sab E L (pre ++ [(L, r)]) = (staticEffs sab (withPT E r)).filter (·.2.layer == L) := by
  unfold lockedEffs staticEffs
  rw [withPT_objs, List.filter_map, List.flatMap_map]
  simp only [List.filter_flatMap, List.filter_map]
  apply fm_congr; intro src _
  rw [hw E r src]
  apply fm_congr; intro si hsi
  obtain ⟨n, hn⟩ := abNow_mem sab E src.p si.1 (List.fst_mem_of_mem_zipIdx hsi)
  obtain ⟨Ls, hs⟩ := h n si.1 hn
  have := firstHit_filter E si.1 src Ls hs L r pre hpre
  show List.map _ ((firstHit E si.1 src (pre ++ [(L, r)])).filter (·.2.1 == L)) =
    List.map _ ((si.1 (withPT E r) (srcAt r src)).filter (·.2.1 == L))
  rw [this]; rfl

theorem stageK_eq (sab : Nat → List Sab) (h : SingleLayer sab) (hw : PTBlindW sab) (ds : List DEff) (E : Game)
    (L : Layer) (r : GO → Int × Int) (rs pre : List (Layer × (GO → Int × Int)))
    (hrs : rs = pre ++ [(L, r)]) (hpre : ∀ p ∈ pre, p.1 ≠ L) :
    stageK sab ds E L rs r = stage sab ds E L r := by
  subst hrs
  funext o
  unfold stageK stage effsK effsAt
  rw [lockedEffs_eq sab h hw E L r pre hpre]
  simp only [List.filter_append, List.append_assoc]

theorem rLock_eq (base : Nat → Int × Int) (sab : Nat → List Sab) (h : SingleLayer sab) (hw : PTBlindW sab)
    (ds : List DEff) (E : Game) : rLock base sab ds E = rStaged base sab ds E := by
  unfold rLock rStaged
  dsimp only
  have e1 : ∀ a, stageK sab ds E .ptCDA [(.ptCDA, a)] a = stage sab ds E .ptCDA a :=
    fun a => stageK_eq sab h hw ds E _ _ _ [] rfl (by simp)
  have e2 : ∀ a b, stageK sab ds E .ptSet [(.ptCDA, a), (.ptSet, b)] b = stage sab ds E .ptSet b :=
    fun a b => stageK_eq sab h hw ds E _ _ _ [(.ptCDA, a)] rfl (by simp)
  have e3 : ∀ a b c, stageK sab ds E .ptMod [(.ptCDA, a), (.ptSet, b), (.ptMod, c)] c
      = stage sab ds E .ptMod c :=
    fun a b c => stageK_eq sab h hw ds E _ _ _ [(.ptCDA, a), (.ptSet, b)] rfl (by simp)
  have e4 : ∀ a b c d, stageK sab ds E .ptSwitch [(.ptCDA, a), (.ptSet, b), (.ptMod, c), (.ptSwitch, d)] d
      = stage sab ds E .ptSwitch d :=
    fun a b c d => stageK_eq sab h hw ds E _ _ _ [(.ptCDA, a), (.ptSet, b), (.ptMod, c)] rfl (by simp)
  rw [e1, e2, e3, e4]

/-- THEOREM (613.6 refinement): for single-layer static abilities the 613.6-locked staged rule
equals the unlocked staged rule -/
theorem ptK_eq_ptL (base sab ds) (h : SingleLayer sab) (hw : PTBlindW sab) : PTLock.ptK base sab ds = PTLayered.ptL base sab ds := by
  funext g o
  unfold PTLock.ptK PTLayered.ptL
  rw [rLock_eq base sab h hw ds]

end CR.PTRefine

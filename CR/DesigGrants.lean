import CR.Designations
import CR.GameBlock
import CR.GameAbil
/-!
# GAPS 134/131: designations in the loop, and the abilities they grant (layer 6)

* `EffI.desig t d on` (GameValid): an effect makes permanent t designated d / no longer d;
  it is one more effect-language instruction, so every whole-game theorem covers it
  (no_invalid_game_state_ever etc. rebuilt with it)
* 701.60c: `SB.Desig.grants` is the rule table designation -> granted abilities; suspected gives
  menace + "can't block". Read by layer 6 (GameAbil.desEffs inside kwOf, so a later "loses all
  abilities" removes them, ruling on suspect) and by the blocker gate (GameBlock.blockersOf via
  Perm.hasD)
* the grant lasts exactly while the designation does: after a zone change (Perm.reborn) or
  `desig t d false` it is gone
-/
namespace CR.DesG
open CR CR.Gm CR.GameValid

theorem fold_keep (k : Nat) : ∀ (l : List SB.Desig) (a : Nat), a.testBit k = true →
    (l.foldl (fun a d => a ||| d.grants) a).testBit k = true
  | [], _, h => h
  | d :: ds, a, h => fold_keep k ds _ (by simp [Nat.testBit_or, h])

theorem fold_mem (k : Nat) : ∀ (l : List SB.Desig) (a : Nat) (d : SB.Desig), d ∈ l → d.grants.testBit k = true →
    (l.foldl (fun a d => a ||| d.grants) a).testBit k = true
  | [], _, _, h, _ => by cases h
  | e :: es, a, d, h, hg => by
    rcases List.mem_cons.mp h with rfl | h
    · exact fold_keep k es _ (by simp [Nat.testBit_or, hg])
    · exact fold_mem k es _ d h hg

/-- every designation's grants are had (Perm.hasD) while it has the designation -/
theorem grants_had (p : SB.Perm) (d : SB.Desig) (k : Nat) (hd : d ∈ p.des) (hg : d.grants.testBit k = true) :
    p.hasD k = true := by
  simp [SB.Perm.hasD, SB.Perm.desKw, fold_mem k p.des 0 d hd hg]

/-- THEOREM (701.60c): a suspected permanent has menace and can't block -/
theorem suspected_menace_cantBlock (p : SB.Perm) (h : SB.Desig.suspected ∈ p.des) :
    p.hasD SB.Flag.menace = true ∧ p.hasD SB.Flag.cantBlock = true :=
  ⟨grants_had p _ _ h (by decide), grants_had p _ _ h (by decide)⟩

/-- with no designations, hasD is just the layered keyword set -/
theorem hasD_nodes (p : SB.Perm) (k : Nat) (h : p.des = []) : p.hasD k = p.has k := by
  simp [SB.Perm.hasD, SB.Perm.desKw, h]

/-- THEOREM (400.7 + 701.60a): the grant ends when the designation does on a zone change: the new
object has exactly its own keywords, and layer 6 gets no designation grant for it -/
theorem grant_ends_zone_change (p : SB.Perm) (k : Nat) : p.reborn.hasD k = p.reborn.has k :=
  hasD_nodes _ k rfl

theorem desEffs_new (o : GO) (h : o.p.des = []) : desEffs o = [] := by
  simp [desEffs, SB.Perm.desKw, h]

/-- every loop move: the object a moved object becomes gets no designation grant -/
theorem moved_no_grant (g : Game) (hv : Valid12 g) (y : GO) (hi : y.p.id = g.fresh) (o : GO) (z : Zone)
    (hy : y ∈ (moveTo g o z).objs) (k : Nat) : y.p.hasD k = y.p.has k :=
  hasD_nodes _ k ((Des.zone_change_clears g hv y hi).1 o z hy)

/-- THEOREM (701.60a "or until ... no longer suspected"): undesignating ends the grant -/
theorem undesig_ends (p : SB.Perm) (d : SB.Desig) : d ∉ (desF d false p).des := by
  simp [desF]

/-- the designate effect really designates: designate then has it -/
theorem desig_has (p : SB.Perm) (d : SB.Desig) : d ∈ (desF d true p).des := by
  unfold desF; simp only [if_true]; split
  · rename_i h; exact List.contains_iff_mem.mp h
  · exact List.mem_cons_self

/-- desig only touches designations: ids, zones, controllers, owners stay -/
theorem desig_run_ids (t : Nat) (d : SB.Desig) (on : Bool) (g : Game) :
    ((EffI.desig t d on).run g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) :=
  onObj_ids g t _ (fun x => ⟨desF_id d on x.p, rfl⟩)

/-- THEOREM (509.1a + 701.60c): no blocker candidate can't block; in particular no suspected creature blocks -/
theorem blockers_can_block (g : Game) (dp : Nat) :
    ∀ i ∈ blockersOf g dp, ∃ o ∈ g.objs, o.p.id = i ∧ o.p.hasD SB.Flag.cantBlock = false := by
  intro i hi
  simp only [blockersOf, List.mem_map, List.mem_filter] at hi
  obtain ⟨o, ⟨ho, hc⟩, rfl⟩ := hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  exact ⟨o, ho, rfl, hc.2⟩

theorem nodup_id_eq : ∀ (l : List GO), (l.map (·.p.id)).Nodup → ∀ a ∈ l, ∀ b ∈ l, a.p.id = b.p.id → a = b
  | [], _, a, ha, _, _, _ => by cases ha
  | x :: xs, h, a, ha, b, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd ⟨b, h2, e.symm⟩ h.1
    · subst h2; exact absurd ⟨a, h1, e⟩ h.1
    · exact nodup_id_eq xs h.2 a h1 b h2 e

theorem suspected_never_blocks (g : Game) (dp : Nat) (o : GO) (ho : o ∈ g.objs) (hu : (g.objs.map (·.p.id)).Nodup)
    (hs : SB.Desig.suspected ∈ o.p.des) : o.p.id ∉ blockersOf g dp := by
  intro hm
  obtain ⟨o', ho', hid, hc⟩ := blockers_can_block g dp _ hm
  have : o' = o := nodup_id_eq _ hu o' ho' o ho hid
  subst this
  rw [(suspected_menace_cantBlock _ hs).2] at hc; cases hc

end CR.DesG

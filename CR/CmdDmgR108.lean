import CR.TeamR104
import CR.GameSpell
/-!
# R108 harvest of the hub edit (commander damage on the real machine): 903.10a, 704.6c, 903.3

Hub (R108): `GO.cmdr` = commander designation (903.3, a property of the card: every zone change
copies the object, so the designation follows it); `SB.Pl.cdm` = combat damage dealt to the player by
each commander over the game; `Gm.prim`'s player-damage primitive records combat damage from a
commander that is not a token or copy (`cdmRec`); `SB.loses` reads 21 from one commander (704.6c),
so the machine's SBA round (`Gm.step`) marks that player as lost. No commander: nothing changes.
-/
namespace CR.CmdDmgR108
open CR CR.Gm

/-- total combat damage recorded for commander key k -/
def total (L : List (Nat × Nat)) (k : Nat) : Nat := ((L.find? (·.1 == k)).map (·.2)).getD 0

/-- THEOREM (903.10a): damage from commander k adds to k's running total -/
theorem total_add (k n : Nat) : ∀ L : List (Nat × Nat), total (addCdm k n L) k = total L k + n
  | [] => by simp [total, addCdm]
  | (k', m) :: r => by
    by_cases h : k' = k
    · subst h; simp [total, addCdm]
    · have := total_add k n r; simp [total, addCdm, h] at this ⊢; exact this

/-- THEOREM (903.10a "the same commander"): damage from commander k does not count toward another
commander's total -/
theorem total_other (k k' n : Nat) (hk : k' ≠ k) : ∀ L : List (Nat × Nat), total (addCdm k n L) k' = total L k' := by
  intro L
  induction L with
  | nil => simp [total, addCdm, Ne.symm hk]
  | cons e r ih =>
    obtain ⟨j, m⟩ := e
    unfold total at ih ⊢
    by_cases h : j = k
    · subst h
      have hb : (j == k') = false := beq_false_of_ne (Ne.symm hk)
      simp [addCdm, List.find?_cons, hb]
    · simp only [addCdm, h, if_false, List.find?_cons]
      by_cases h2 : j = k'
      · subst h2; simp
      · have hb : (j == k') = false := beq_false_of_ne h2
        simp only [hb]; exact ih

theorem total_mem (L : List (Nat × Nat)) (k : Nat) (h : 21 ≤ total L k) : L.any (fun e => decide (21 ≤ e.2)) = true := by
  unfold total at h
  cases hf : L.find? (·.1 == k) with
  | none => simp [hf] at h
  | some e =>
    simp [hf] at h
    exact List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hf, by simp [h]⟩

/-- THEOREM (903.10a on the machine): combat damage n > 0 dealt to a player still in the game by an
object that carries commander designation k and is not a token or copy is added to that player's
total for k (everything else about the player record as before) -/
theorem combat_recorded (src : Nat) (g : Game) (pl n k : Nat) (o : GO) (p : SB.Pl)
    (hn : n ≠ 0) (hl : liveP g pl = true) (hp : g.pls[pl]? = some p)
    (ho : g.objs.find? (·.p.id == src) = some o) (ht : o.token = false) (hc : o.copy = false) (hk : o.cmdr = some k) :
    ((prim src g (.dmgPl pl n true)).pls[pl]?).map (fun q => total q.cdm k) = some (total p.cdm k + n) := by
  have hkey : cmdKey g src = some k := by simp [cmdKey, ho, ht, hc, hk]
  simp [prim, hn, hl, cdmPls, hkey, setLife, hp, total_add]

/-- THEOREM (903.10a "combat damage"): noncombat damage is never recorded -/
theorem noncombat_not_recorded (src : Nat) (g : Game) (pl n : Nat) :
    (prim src g (.dmgPl pl n false)).pls.map (·.cdm) = g.pls.map (·.cdm) := by
  simp only [prim]; split
  · rfl
  · simp only [cdmRec_eq, cdmPls, Bool.false_eq_true, ite_false, setLife]
    apply List.ext_getElem?; intro i; simp only [List.getElem?_map, List.getElem?_modify]
    by_cases h : pl = i <;> simp [h, Function.comp_def]

/-- THEOREM (903.10a, a copy or token of a commander is not a commander): damage from a token or a
copy is never recorded -/
theorem copy_not_recorded (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) (o : GO)
    (ho : g.objs.find? (·.p.id == src) = some o) (ht : (o.token || o.copy) = true) :
    (prim src g (.dmgPl pl n cmb)).pls.map (·.cdm) = g.pls.map (·.cdm) := by
  have hkey : cmdKey g src = none := by simp [cmdKey, ho, ht]
  simp only [prim]; split
  · rfl
  · simp only [cdmRec_eq, cdmPls, hkey, ite_self, setLife]
    apply List.ext_getElem?; intro i; simp only [List.getElem?_map, List.getElem?_modify]
    by_cases h : pl = i <;> simp [h, Function.comp_def]

/-- THEOREM (903.3: the commander designation stays with the card through zone changes): the new
object a zone change makes has the same commander designation -/
theorem move_keeps_cmdr (g : Game) (o : GO) (z : Zone) :
    ∃ x ∈ (moveTo g o z).objs, x.p.id = g.fresh ∧ x.zone = z ∧ x.cmdr = o.cmdr :=
  ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp, rfl, rfl⟩

/-- THEOREM (704.6c, 903.10a on the machine's SBA round): a player still in the game who has been
dealt 21 or more combat damage by the same commander loses the game (games without shared life
or emperors) -/
theorem cmd21_loses (g : Game) (k c : Nat) (p : SB.Pl) (hs : shared g = false) (he : empG g = false)
    (hk : g.pls[k]? = some p) (hin : p.lost = false) (enabled : p.commanderDamageLoses = true) (h21 : 21 ≤ total p.cdm c) :
    ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have hl : SB.loses p = true := by simp [SB.loses, hin, enabled, total_mem p.cdm c h21]
  have ha : applies g = true := by
    have : (plView g).any SB.loses = true := by
      rw [TeamR104.plain_view g hs he]; exact List.any_eq_true.mpr ⟨p, List.mem_of_getElem? hk, hl⟩
    simp [applies, SB.applies, bfView, bfViewB, this]
  refine ⟨{ p with lost := true }, ?_, rfl⟩
  simp only [step, ha, if_true, TeamR104.plain_mark g hs he, List.getElem?_map, hk, Option.map_some, hl]

/-- THEOREM (704.6c in a Two-Headed Giant Commander game, 810): the same with shared life: the
player's own commander-damage total is read by the team view -/
theorem cmd21_loses_shared (g : Game) (k c : Nat) (p : SB.Pl) (hs : shared g = true)
    (hk : g.pls[k]? = some p) (hin : p.lost = false) (enabled : p.commanderDamageLoses = true) (h21 : 21 ≤ total p.cdm c) :
    ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have hl : SB.loses (tv g k p) = true := by rw [TeamR104.tv_loses]; simp [hin, enabled, total_mem p.cdm c h21]
  rw [TeamR104.step_get g k p hs hk (TeamR104.applies_of g k p hs hk hl), if_pos hl]; exact ⟨_, rfl, rfl⟩

/-- a concrete model of the hypotheses: one player, not lost, 21 from commander 0 -/
example : 21 ≤ total ({ life := 5, poison := 0, drewEmpty := false, lost := false, cdm := [(0, 21)] } : SB.Pl).cdm 0 := by decide

end CR.CmdDmgR108

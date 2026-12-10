import CR.GameValidAllP5
/-!
# 104.3 / 603.10f "loses the game" as an event of the loop (R27, GAPS 318)

`Event.lost pl` (Events, looksBack = true, 603.10f) is now EMITTED by the loop:
* 704.5a-c (state-based losses): the SBA round `Gm.step` appends `lostEvs g`, one event per
  player it makes lose (step_lost); the 117.5 window collects triggers from them (GameWin.wstep's
  event list includes `lostEvs`, wstep_new_lost)
* 104.3a (concession): `concedeG` appends `.lost pl` when pl had not lost yet (concede_event), and
  nothing when pl was already out (concede_twice: no second loss)
-/
namespace CR.LossEvents
open CR CR.Gm CR.GameValid CR.GameValidAll

private theorem evl_len (g : Game) : ∀ (k : Nat) (ps : List SB.Pl), (evl g k ps).length = ps.length
  | _, [] => rfl
  | k, _ :: ps => by simp [evl, evl_len g (k+1) ps]

theorem plView_length (g : Game) : (plView g).length = g.pls.length := by
  unfold plView; split <;> (try split) <;> simp [tvl_length, evl_len]

theorem lostEvs_mem (g : Game) (k : Nat) :
    Event.lost k ∈ lostEvs g ↔ k < g.pls.length ∧ ((plView g)[k]?.map SB.loses).getD false = true := by
  simp [lostEvs]

/-- THEOREM (704.5a-c + 603.10f; 810.8 in a shared-team game, where the SBA check reads the team view
`plView`): when the SBA round applies, every player it makes lose has a "lost" event in the round's events -/
theorem step_lost (g : Game) (k : Nat) (ha : applies g = true) (p : SB.Pl) (hp : (plView g)[k]? = some p)
    (hl : SB.loses p = true) : Event.lost k ∈ (step g).sevs := by
  have hk : k < g.pls.length := by
    rcases Nat.lt_or_ge k g.pls.length with h | h
    · exact h
    · rw [List.getElem?_eq_none (by rw [plView_length]; exact h)] at hp; cases hp
  have hm : Event.lost k ∈ lostEvs g := (lostEvs_mem g k).mpr ⟨hk, by simp [hp, hl]⟩
  unfold step; rw [if_pos ha]
  exact List.mem_append_left _ (List.mem_append_right _ hm)

/-- the window's SBA round hands those events to trigger collection -/
theorem wstep_new_lost (g : Game) (k : Nat) (h : Event.lost k ∈ lostEvs g) :
    Event.lost k ∈ (run (bfView g) g.fresh g.objs).2.1 ++ lostEvs g :=
  List.mem_append_right _ h

/-- THEOREM (104.3a + 603.10f): a player still in the game who concedes produces one "lost" event -/
theorem concede_event (g : Game) (pl : Nat) (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = false) :
    (concedeG g pl).evs = g.evs ++ [.lost pl] := by
  simp [concedeG, hp, hl]

/-- a player already out of the game produces no second "lost" event -/
theorem concede_twice (g : Game) (pl : Nat) (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = true) :
    (concedeG g pl).evs = g.evs := by
  simp [concedeG, hp, hl]

end CR.LossEvents

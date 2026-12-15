import CR.GameValidAllP3
/-!
# 603.9 on the loop: "whenever a player loses the game" sees every loss (R34)

603.9: triggered abilities that trigger when a player loses the game trigger when a player loses or
leaves the game, regardless of the reason. The loop has two ways out of a game and both emit the
same event `Event.lost pl` that such triggers look for:
* a state-based loss (704.5a/b/c: life 0 or less, drew from an empty library, ten poison counters):
  every player the SBA round makes lose is in the round's event list (Game.lostEvs, which the
  window's SBA round hands to trigger collection, GameWin.wstep), and no one else is;
* conceding (104.3a, GameValidAllP3.concedeG): the player loses and the event is emitted once (a
  player who already lost emits nothing new).
-/
namespace CR.LoseTriggers
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

private theorem evl_len (g : Game) : ∀ (k : Nat) (ps : List SB.Pl), (evl g k ps).length = ps.length
  | _, [] => rfl
  | k, _ :: ps => by simp [evl, evl_len g (k+1) ps]

/-- THEOREM (603.9, 704.5a-c; 810.8 via the team view plView): every player an SBA round makes lose is in the round's loss events -/
theorem sba_loss_event (g : Game) (k : Nat) (h : ((plView g)[k]?.map SB.loses).getD false = true) :
    Event.lost k ∈ lostEvs g := by
  have hk : k < g.pls.length := by
    have e0 : (plView g).length = g.pls.length := by unfold plView; split <;> (try split) <;> simp [tvl_length, evl_len]
    rw [← e0]
    cases e : (plView g)[k]? with
    | none => rw [e] at h; simp at h
    | some _ => exact (List.getElem?_eq_some_iff.mp e).1
  exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, h⟩, rfl⟩

/-- THEOREM (603.9): the round's loss events name only players who lose in that round -/
theorem sba_loss_only (g : Game) (k : Nat) (h : Event.lost k ∈ lostEvs g) :
    ((plView g)[k]?.map SB.loses).getD false = true := by
  obtain ⟨j, hj, e⟩ := List.mem_map.mp h
  cases e; exact (List.mem_filter.mp hj).2

/-- THEOREM (104.3a, 603.9): conceding makes the player lose and emits the loss event -/
theorem concede_event (g : Game) (pl : Nat) (p : SB.Pl) (hp : g.pls[pl]? = some p) (hn : p.lost = false) :
    Event.lost pl ∈ (concedeG g pl).evs ∧ ((concedeG g pl).pls[pl]?.map (·.lost)) = some true := by
  refine ⟨?_, ?_⟩
  · simp [concedeG, hp, hn]
  · simp [concedeG, hp]

/-- THEOREM (603.9, 800.4a): a player already out of the game emits no second loss event by conceding -/
theorem concede_once (g : Game) (pl : Nat) (h : (g.pls[pl]?.map (·.lost)).getD true = true) :
    (concedeG g pl).evs = g.evs := by
  simp [concedeG, h]


/-- THEOREM (603.9, 603.10f): an SBA round of the trigger window hands the loss events of that round to
trigger collection, next to the other events it caused -/
theorem round_sees_losses (abil : GO → List GPat) (s : WG) (h : applies s.g = true) :
    ∃ pre post, (wstep abil s).pend = s.pend ++ sbaWaiting s (step s.g)
      (wnew s (step s.g) (collect abil s.g (step s.g) (pre ++ lostEvs s.g ++ post))) := by
  unfold wstep; rw [if_pos h]; exact ⟨_, _, rfl⟩

end CR.LoseTriggers

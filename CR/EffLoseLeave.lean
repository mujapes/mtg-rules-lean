import CR.EffWinLose
import CR.GameLeaveAll
set_option linter.deprecated false
/-!
# 104.3e / 104.5 / 800.4a: a player made to lose by an effect leaves the game (R39)

`EffI.lose` sets the lost flag; the loop's purge (GameLeaveAll.purgeAll, run after every input by
`lstep` via `purgeFC`) reads that flag (`lostAt`), so after the next window none of the loser's
objects remain. The SBA "lost" event (Game.lostEvs) is keyed on `SB.loses`, which requires
`!p.lost`; R40 (GAPS 353): `loseRun` itself emits `loseEvs`, one `Event.lost` per newly lost player.
-/
namespace CR.EffLoseLeave
open CR CR.Gm CR.GameValid CR.GameLeaveAll

/-- the effect's loser is seen as lost by the 800.4a purge -/
theorem lose_lostAt (who : Game → List Nat) (g : Game) (q : Nat) (hq : q ∈ who g) (hl : q < g.pls.length) :
    lostAt ((EffI.lose who).run g) q = true := by
  obtain ⟨p, hp⟩ : ∃ p, g.pls[q]? = some p := ⟨g.pls[q], List.getElem?_eq_getElem hl⟩
  simp [lostAt, EffWinLose.lose_lost who g q hq p hp]

/-- 800.4a: after the purge of a state whose game came from `EffI.lose`, the loser has no objects outside ante -/
theorem lose_leaves (who : Game → List Nat) (g : Game) (s : WG) (hs : s.g = (EffI.lose who).run g)
    (q : Nat) (hq : q ∈ who g) (hl : q < g.pls.length) :
    ∀ o ∈ (purgeAll s).g.objs, o.zone ≠ .ante → o.owner ≠ q :=
  purgeAll_clean s q (hs ▸ lose_lostAt who g q hq hl)


/-- 104.5: either a loss or a global draw uses the same departure
cleanup, without turning a drawn player's result into a loss. -/
theorem draw_leaves (s : WG) (q : Nat) (hq : q < s.g.pls.length)
    (hd : EffWinLose.globalDraw s.g = true) :
    ∀ o ∈ (purgeAll s).g.objs, o.zone ≠ .ante → o.owner ≠ q := by
  apply purgeAll_clean
  simp [lostAt, List.getElem?_eq_getElem hq, hd]

/-- 603.10f (R40): the effect emits `Event.lost q` iff q is in range, in `who g`, and not already lost -/
theorem lose_event_iff (who : Game → List Nat) (g : Game) (q : Nat) :
    Event.lost q ∈ ((EffI.lose who).run g).sevs ↔
      Event.lost q ∈ g.sevs ∨ (q ∈ who g ∧ ∃ p, g.pls[q]? = some p ∧ p.lost = false) := by
  show Event.lost q ∈ g.sevs ++ loseEvs who g ↔ _
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · right
      simp only [loseEvs, List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨k, ⟨hk, hc⟩, he⟩ := h
      cases he
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      rw [List.getElem?_eq_getElem hk] at hc
      exact ⟨hc.1, g.pls[q]'hk, List.getElem?_eq_getElem hk, by simpa using hc.2⟩
  · rintro (h | ⟨hq, p, hp, hl⟩)
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ ?_
      have hk := (List.getElem?_eq_some_iff.1 hp).1
      simp only [loseEvs, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨q, ⟨hk, by simp [hq, hp, hl]⟩, rfl⟩

/-- 603.10f (R40): an already-lost player gets no new lost event from the effect -/
theorem lose_no_event_lost (who : Game → List Nat) (g : Game) (q : Nat) (p : SB.Pl) (hp : g.pls[q]? = some p)
    (h : p.lost = true) (hn : Event.lost q ∉ g.sevs) : Event.lost q ∉ ((EffI.lose who).run g).sevs := by
  rw [lose_event_iff]; rintro (h' | ⟨_, p', hp', hl⟩)
  · exact hn h'
  · rw [hp] at hp'; cases hp'; simp [h] at hl

/-- R40: the new events are exactly `loseEvs` appended; objects unchanged -/
theorem lose_sevs_objs (who : Game → List Nat) (g : Game) :
    ((EffI.lose who).run g).sevs = g.sevs ++ loseEvs who g ∧ ((EffI.lose who).run g).objs = g.objs := ⟨rfl, rfl⟩

/-- 800.4g: the resolving object's controller selects a replacement
decision maker. Prefer a live opponent when the original choice was
assigned to an opponent. -/
def effectChooser (g : Game) (controller original key : Nat) (opponentChoice : Bool) : Option Nat :=
  if liveP g original && !lostAt g original then some original else
    let live := (List.range g.pls.length).filter (fun seat => !lostAt g seat)
    let opponents := live.filter (fun seat => teamOf g seat != teamOf g controller)
    let eligible := if opponentChoice && !opponents.isEmpty then opponents else live
    let chosen := g.picks (controller, key)
    if eligible.contains chosen then some chosen else eligible.head?

/-- 800.4h: for a decision required by a rule, use the next live
seat in the standard turn order. -/
def ruleChooser (g : Game) (original : Nat) : Option Nat :=
  if liveP g original && !lostAt g original then some original else
    (nextSeatOffset g.pls.length g original (fun seat => !lostAt g seat)).map
      (fun offset => (original + 1 + offset) % g.pls.length)

private def runWithChooser (chooser : Game → Option Nat) (effect : Nat → EffI) : EffI :=
  .look (fun g => ((chooser g).map (· + 1)).getD 0) fun
  | 0 => .prims 0 []
  | seat + 1 => effect seat

def withEffectChooser (controller original key : Nat) (opponentChoice : Bool)
    (decision : Nat → EffI) : EffI :=
  runWithChooser (fun g => effectChooser g controller original key opponentChoice) decision

def withRuleChooser (original : Nat) (decision : Nat → EffI) : EffI :=
  runWithChooser (fun g => ruleChooser g original) decision

private def departedChooserExample : Game :=
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [], fresh := 0, pls := [live, { live with lost := true }, live, live]
    team := some (fun seat => if seat == 0 || seat == 2 then 0 else 1)
    picks := fun key => if key.2 == 0 then 2 else 1 }

theorem departed_chooser_prefers_opponent :
    effectChooser departedChooserExample 0 1 0 true = some 3 ∧
      effectChooser departedChooserExample 0 1 0 false = some 2 ∧
      ruleChooser departedChooserExample 1 = some 2 := by
  decide

theorem reassigned_effect_runs_choice :
    let effect := withEffectChooser 0 1 0 true fun seat =>
      .choose seat 1 false 0 2 (fun _ _ => true) fun value =>
        .book (fun g => { g with evs := g.evs ++ [.ext 0 [seat, value]] })
          (fun g => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)
    (effect.run departedChooserExample).evs = [.ext 0 [3, 1]] := by
  decide

end CR.EffLoseLeave

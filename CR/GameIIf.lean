import CR.GameTrig
import CR.IntervIf
/-!
# 603.4 on the game: triggers with an intervening "if"
`cond k g` = the intervening condition of ability key k (object id, ability index) read on a
game state. At trigger time it is read on the same state the event is looked at (603.10 look-back
included); on resolution IIf.resolve reads it again.
-/
namespace CR.Gm
open CR.SB

def firesC (abil : Nat → List GPat) (cond : Nat × Nat → Game → Bool) (pre post : Game) (e : Event) :
    List (Waiting (Nat × Nat)) :=
  (fires abil pre post e).filter fun w => cond w.2 (lookIn pre post e)

/-- no intervening ifs (all true) = the old trigger rule -/
theorem firesC_true (abil : Nat → List GPat) (pre post : Game) (e : Event) :
    firesC abil (fun _ _ => true) pre post e = fires abil pre post e := by
  simp [firesC]

/-- every trigger that fires with an intervening if also fires without it -/
theorem firesC_sub (abil : Nat → List GPat) (cond : Nat × Nat → Game → Bool) (pre post : Game) (e : Event)
    (w : Waiting (Nat × Nat)) (h : w ∈ firesC abil cond pre post e) : w ∈ fires abil pre post e :=
  (List.mem_filter.mp h).1

/-- 603.4: condition false at the event => that ability does not trigger -/
theorem firesC_false (abil : Nat → List GPat) (cond : Nat × Nat → Game → Bool) (pre post : Game) (e : Event)
    (w : Waiting (Nat × Nat)) (hc : cond w.2 (lookIn pre post e) = false) : w ∉ firesC abil cond pre post e := by
  intro h; have := (List.mem_filter.mp h).2; simp_all
end CR.Gm

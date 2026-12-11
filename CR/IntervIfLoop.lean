import CR.TrigLoop
import CR.WinTrigRules
/-!
# 603.4 on the loop: the intervening "if" checked when the ability triggers (R36, GAPS 348 closed)

* 603.4 "A triggered ability may read 'When/Whenever/At [trigger event], if [condition], [effect].' When the
  trigger event occurs, the ability checks whether the stated condition is true. The ability triggers only
  if it is; otherwise it does nothing. If the ability triggers, it checks the stated condition again as it
  resolves. If the condition isn't true at that time, the ability is removed from the stack and does
  nothing."
Card data Rules.tif key game (R36); a game starts with WG.wif = Rules.tif and no step changes it
(WinDataFixed.lrun_rules). Trigger time: the loop's trigger step after a move (GameValidAllP2.trigC) and the
SBA-round window (GameWin.wnew) keep a triggered instance only if its condition holds on the game right
after the event. Resolution: CR/IntervIfRes (iifE). Delayed triggers are not filtered (their conditions
are part of their own pattern).
-/
namespace CR.IntervIfLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (603.4, SBA window): every instance an SBA round collects has its intervening condition true
on the board after that round -/
theorem window_if_holds (s : WG) (g : Game) (l : List (Waiting (Nat × Nat))) (w : Waiting (Nat × Nat))
    (h : w ∈ wnew s g l) : s.wif w.ab g = true :=
  (List.mem_filter.mp h).2

/-- THEOREM (603.4, SBA window): condition false: that instance does not trigger -/
theorem window_if_false (s : WG) (g : Game) (l : List (Waiting (Nat × Nat))) (w : Waiting (Nat × Nat))
    (hf : s.wif w.ab g = false) : w ∉ wnew s g l := fun h => by
  rw [window_if_holds s g l w h] at hf; cases hf

/-- THEOREM (603.4 on the loop's trigger step): every ability in the waiting list after a move was waiting
before, or is one of the move's delayed triggers, or is a new instance whose intervening condition holds on
the game after the move: one whose condition is false does not trigger -/
theorem loop_if_holds (abil fx once pre) (cc : CC) :
    ∃ rest : List (Waiting (Nat × Nat)), ∀ w ∈ (trigC abil fx once pre cc).c.ps.s.pend, w ∈ cc.c.ps.s.pend ∨ w ∈ rest ∨
      (w ∈ trigNew abil fx once pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length))
        ((GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)).evs.drop pre.evs.length) ∧
       cc.c.ps.s.wif w.ab (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) = true) := by
  obtain ⟨rest, h⟩ := TrigLoop.trigC_pend abil fx once pre cc
  refine ⟨rest, fun w hw => ?_⟩
  rw [h] at hw
  rcases List.mem_append.mp hw with h1 | h1
  · exact .inl h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact .inr (.inr (List.mem_filter.mp h2))
    · exact .inr (.inl h2)

/-- THEOREM (603.4 with no intervening if): all conditions true: the window is the one without 603.4 -/
theorem window_no_if (s : WG) (g : Game) (l : List (Waiting (Nat × Nat))) (h : ∀ k, s.wif k g = true) :
    wnew s g l = TrigMulti.more (s.wmore g) (TrigMulti.onceT s.wonce (wdone g) l) := by
  simp [wnew, h]

end CR.IntervIfLoop

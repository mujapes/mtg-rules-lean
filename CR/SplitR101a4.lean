import CR.CardTypesP1
import CR.PrintedLD
import CR.DungeonSba
import CR.PlayerCtrGame
import CR.GamePass
/-!
# R101: 310.4b (a battle enters with its printed defense), 309.7 (completing a dungeon as it is
removed), 107.17a (ticket cost removes ticket counters), 117.3b (active player gets priority after
a resolution)
-/
namespace CR.SplitR101a4
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- 310.4b: a permanent spell entering the battlefield from the stack has its printed defense -/
theorem battle_enters_defense (g : Game) (t : Nat) (y : GO) (hy : y ∈ (moveStackObj g t .battlefield).objs)
    (hi : y.p.id = g.fresh) (hv : Valid12 g)
    (hH : g.phyl.find? (·.1 == t) = none) (hcp : ∀ o, g.entCp o = 0) :
    ∃ o ∈ g.objs, o.zone = .stack ∧ y.p.defense = o.p.defP.getD o.p.defense :=
  let ⟨o, h1, h2, _, h4⟩ := CardTypes.enters_with_printed g t .battlefield y hy hi hv rfl hH hcp; ⟨o, h1, h2, h4⟩

/-- Before an ordinary battle entry the card's printed defense is
read on the stack, and that same number initializes its counters. -/
theorem battle_printed_defense (g : Game) (t : Nat) (y : GO)
    (hy : y ∈ (moveStackObj g t .battlefield).objs) (hi : y.p.id = g.fresh)
    (hv : Valid12 g) (hH : g.phyl.find? (·.1 == t) = none) (hcp : ∀ o, g.entCp o = 0) :
    ∃ o ∈ g.objs, o.zone = .stack ∧ y.p.defense = PrintedLD.defNow o := by
  obtain ⟨o, present, stack, defense⟩ := battle_enters_defense g t y hy hi hv hH hcp
  exact ⟨o, present, stack, by simpa [PrintedLD.defNow, stack] using defense⟩

/-- 309.7: the SBA that removes a finished dungeon counts it as completed -/
theorem dungeon_completed (ds : Nat → Dng.Dungeon) (s : Dng.St) (d r : Nat) (h : s.cur = some (d, r))
    (hb : (ds d).exits r = []) : (Dng.sba ds false s).completed = s.completed + 1 :=
  (Dng.sba_completes ds s d r h hb).2

/-- 107.17a: paying a ticket cost of n removes exactly n ticket counters from the payer -/
theorem ticket_paid (g : Game) (pl n : Nat) (g' : Game) (e : payPC g pl PK.ticket n = some g') :
    g'.pctr pl PK.ticket = g.pctr pl PK.ticket - n :=
  payPC_removes g pl PK.ticket n g' e

/-- 117.3b: when all players pass on a nonempty stack, after the resolution priority goes to the active player or the next live seat -/
theorem active_after_resolve (t abil eff) (p : PS) (h : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack ≠ []) :
    (gpassPrepared t abil eff p).holder = resolutionPriority t (gpassPrepared t abil eff p).s.g p.active :=
  (gpass_prepared_resolves t abil eff p h hs).1

end CR.SplitR101a4

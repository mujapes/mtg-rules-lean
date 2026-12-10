import CR.GameValidP3
/-!
# 118.12 "[A player] may [do something]. If [they do / don't], [effect]" in the loop's effects

The resolution-time cost is an ordinary EffI; the choice is the player's pick (Game.picks, a
loop input, 608.2d via EffI.choose). Option 0 = decline, option 1 = pay; an out-of-range pick
counts as declining. The "if they do" clause reads the CHOICE (118.12), not what the cost's
events turned out to be: a chosen cost that changes nothing (the thing to sacrifice is already
gone) still counts as done.
-/
namespace CR.IfYouDo
open CR CR.Gm CR.GameValid

/-- "pl may [cost]. If pl does, [yes]. If pl doesn't, [no]." (choice key k) -/
def mayDo (pl k : Nat) (cost yes no : EffI) : EffI :=
  .choose pl k true 0 2 (fun _ _ => true) (fun i => if i = 1 then .seq cost yes else no)

def skip : EffI := .prims 0 []

theorem skip_run (g : Game) : skip.run g = g := by simp [skip, EffI.run, runPrims]

/-- 118.12: paying runs the cost, then the "if you do" effect -/
theorem may_paid (pl k : Nat) (cost yes no : EffI) (g : Game) (h : g.picks (pl, k) = 1) :
    (mayDo pl k cost yes no).run g = yes.run (cost.run g) := by
  simp [mayDo, EffI.run, pickC, h]

/-- 118.12: declining runs only the "if you don't" effect -/
theorem may_declined (pl k : Nat) (cost yes no : EffI) (g : Game) (h : g.picks (pl, k) ≠ 1) :
    (mayDo pl k cost yes no).run g = no.run g := by
  simp only [mayDo, EffI.run, pickC]
  by_cases h2 : g.picks (pl, k) < 2
  · simp [h2, h]
  · simp [h2]; rfl

/-- 118.12 headline: the clause checks the choice, regardless of what the cost did: a chosen
cost that changes nothing still gives the "if you do" effect -/
theorem choice_not_events (pl k : Nat) (cost yes no : EffI) (g : Game) (h : g.picks (pl, k) = 1)
    (hc : cost.run g = g) : (mayDo pl k cost yes no).run g = yes.run g := by
  rw [may_paid pl k cost yes no g h, hc]

/-- 118.12a: "[do X] unless pl [does Y]" = "pl may [Y]. If pl doesn't, [X]" -/
def unlessDo (pl k : Nat) (y x : EffI) : EffI := mayDo pl k y skip x

theorem unless_paid (pl k : Nat) (y x : EffI) (g : Game) (h : g.picks (pl, k) = 1) :
    (unlessDo pl k y x).run g = y.run g := by
  rw [unlessDo, may_paid pl k y skip x g h, skip_run]

theorem unless_not_paid (pl k : Nat) (y x : EffI) (g : Game) (h : g.picks (pl, k) ≠ 1) :
    (unlessDo pl k y x).run g = x.run g := may_declined pl k y skip x g h

/-- 118.12b: "you may search ... If you do" checks the choice to search: finding nothing
(a search that changes nothing) still counts -/
theorem search_counts (pl k : Nat) (search yes : EffI) (g : Game) (h : g.picks (pl, k) = 1)
    (hs : search.run g = g) : (mayDo pl k search yes skip).run g = yes.run g :=
  choice_not_events pl k search yes skip g h hs

end CR.IfYouDo

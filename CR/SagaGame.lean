import CR.CounterGame
import CR.SagaChapter
/-!
# 107.15a/b chapter triggers on the real Game (SagaChapter connected, R14)

Lore counters are SB.Perm.lore, kind 4 of the Game's counter board (CounterGame). Putting n lore
counters on a Saga with `gput` triggers exactly the chapters SagaChapter.fired names for the lore
count before and after; every standalone theorem carries over.
-/
namespace CR.Gm
open CR.CG

/-- 714.2b: the lore counter kind of CounterGame's board -/
def loreK : Nat := 4

/-- 107.15a on the Game: the chapters of `chs` triggered by putting n lore counters on o -/
def chaptersG (chs : List Nat) (g : Game) (o n : Nat) : List Nat :=
  CR.SagaChapter.fired chs (board g o loreK) (board (gput g o loreK n) o loreK)

/-- putting n lore counters on a battlefield Saga raises its lore count by exactly n -/
theorem lore_put (g : Game) (o n : Nat) (hon : (g.objs.find? (isO o)).isSome) :
    board (gput g o loreK n) o loreK = board g o loreK + n := by
  rw [board_gput g o loreK n (by decide) hon]; simp [Ctr.put]

/-- 107.15a: exactly the chapters strictly above the old lore count and at most the new one -/
theorem chaptersG_iff (chs : List Nat) (g : Game) (o n c : Nat) (hon : (g.objs.find? (isO o)).isSome) :
    c ∈ chaptersG chs g o n ↔ c ∈ chs ∧ board g o loreK < c ∧ c ≤ board g o loreK + n := by
  unfold chaptersG; rw [lore_put g o n hon]; exact CR.SagaChapter.fired_iff _ _ _ _

/-- no lore counters added: no chapter triggers -/
theorem chaptersG_zero (chs : List Nat) (g : Game) (o : Nat) (hon : (g.objs.find? (isO o)).isSome) :
    chaptersG chs g o 0 = [] := by
  unfold chaptersG; rw [lore_put g o 0 hon]; exact CR.SagaChapter.none_without_increase _ _ _ (by omega)

/-- a chapter already reached never triggers again -/
theorem chaptersG_reached (chs : List Nat) (g : Game) (o n c : Nat) (hon : (g.objs.find? (isO o)).isSome)
    (hc : c ≤ board g o loreK) : c ∉ chaptersG chs g o n := by
  rw [chaptersG_iff _ _ _ _ _ hon]; omega

end CR.Gm

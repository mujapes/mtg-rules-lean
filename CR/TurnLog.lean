/-!
# GAP 92 (700.10/11/14/17): per-turn history (descended, mana spent on spells, activations...)
General rule: state carries one per-turn event log; every "this turn" query is a fold over it;
the log is cleared exactly at the start of each turn (untap step begins).
-/
namespace CR.TurnLog

inductive Ev | descended | spentOnSpell (n : Nat) | activated (src : Nat)

def descendedCount (l : List Ev) : Nat := (l.filter (fun | .descended => true | _ => false)).length

def manaSpent (l : List Ev) : Nat := l.foldl (fun a e => match e with | .spentOnSpell n => a + n | _ => a) 0

def newTurn (_l : List Ev) : List Ev := []

theorem reset_descend (l : List Ev) : descendedCount (newTurn l) = 0 := rfl
theorem count_two : descendedCount [.descended, .activated 3, .descended] = 2 := rfl
theorem spent_sum : manaSpent [.spentOnSpell 2, .descended, .spentOnSpell 3] = 5 := rfl

end CR.TurnLog

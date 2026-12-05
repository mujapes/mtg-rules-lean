/-!
# 702.83 exalted ("whenever a creature you control attacks alone, it gets +1/+1 until end of turn")
* 506.5 attacks alone = it is the only creature declared as an attacker in that combat
  (by anyone, multiplayer included)
* each instance on each permanent you control triggers separately (702.83b)
-/
namespace CR.Exal

def alone (attackers : List Nat) : Option Nat := match attackers with | [a] => some a | _ => none

/-- bonus to the lone attacker = number of exalted instances among your permanents -/
def bonus (instances : List Nat) (attackers : List Nat) : Nat :=
  match alone attackers with | some _ => instances.sum | none => 0

theorem two_attackers_none (i : List Nat) (a b : Nat) (r : List Nat) : bonus i (a :: b :: r) = 0 := rfl
theorem alone_gets_all (i : List Nat) (a : Nat) : bonus i [a] = i.sum := rfl
theorem bonus_split (i j : List Nat) (a : List Nat) : bonus (i ++ j) a = bonus i a + bonus j a := by
  unfold bonus; split <;> simp [List.sum_append]
end CR.Exal

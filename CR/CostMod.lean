import CR.Casting
/-!
# 601.2f total cost: one general machine for cost-changing keywords

* 601.2f total cost = (mana cost OR one alternative cost, 118.9a) + all additional costs
          + cost increases, then cost reductions; locked in afterwards
* 118.9a at most one alternative cost (flashback, overload, surge, spectacle, prowl, emerge,
          bestow, ... are alternative costs: `base`)
* 118.8  additional costs (kicker, multikicker 702.33c repeated, entwine, buyback, splice,
          bargain, ... : `adds`) add to it
* 601.2f reductions (affinity 702.41, undaunted, convoke-style are NOT reductions: 702.51 pays)
          reduce only the generic part and never below zero
Keywords only choose WHICH base and which adds; the arithmetic is this one file.
-/
namespace CR

def Mana.add (a b : Mana) : Mana := ⟨a.w + b.w, a.u + b.u, a.b + b.b, a.r + b.r, a.g + b.g, a.c + b.c⟩
def Cost.add (a b : Cost) : Cost := ⟨a.colored.add b.colored, a.generic + b.generic, a.snowS + b.snowS, a.phy.add b.phy⟩
def Cost.zero : Cost := ⟨{}, 0, 0, {}⟩

def addAll (base : Cost) (adds : List Cost) : Cost := adds.foldl Cost.add base

/-- 601.2f: base (mana cost or one alternative), plus additional costs, plus increases, minus reductions -/
def total (base : Cost) (adds : List Cost) (incr red : Nat) : Cost :=
  totalCost (addAll base adds) incr red

theorem Mana.add_comm (a b : Mana) : a.add b = b.add a := by
  simp only [Mana.add]; congr 1 <;> omega
theorem Mana.add_assoc (a b c : Mana) : (a.add b).add c = a.add (b.add c) := by
  simp only [Mana.add]; congr 1 <;> omega
theorem Cost.add_comm (a b : Cost) : a.add b = b.add a := by
  simp only [Cost.add, Mana.add_comm, Nat.add_comm]
theorem Cost.add_assoc (a b c : Cost) : (a.add b).add c = a.add (b.add c) := by
  simp only [Cost.add, Mana.add_assoc, Nat.add_assoc]

/-- additional costs can be added in any order (601.2f does not order them) -/
theorem addAll_perm (base : Cost) (l1 l2 : List Cost) (h : l1.Perm l2) : addAll base l1 = addAll base l2 :=
  h.foldl_eq' (fun x _ y _ z => by rw [Cost.add_assoc, Cost.add_comm x y, ← Cost.add_assoc]) base

/-- reductions touch only generic mana: colored requirements are never reduced -/
theorem total_colored (base adds incr red) : (total base adds incr red).colored = (addAll base adds).colored := rfl

/-- 601.2f: the generic part never goes below zero, however large the reduction -/
theorem total_generic_big (base adds incr red) (h : (addAll base adds).generic + incr ≤ red) :
    (total base adds incr red).generic = 0 := by
  simp [total, totalCost]; omega

/-- 702.33c multikicker paid k times = k copies of its cost added -/
theorem addAll_replicate_generic (base k : Cost) (n : Nat) :
    (addAll base (List.replicate n k)).generic = base.generic + n * k.generic := by
  induction n generalizing base with
  | zero => simp [addAll]
  | succ n ih =>
    simp only [addAll, List.replicate_succ, List.foldl_cons] at ih ⊢
    rw [ih]; simp [Cost.add, Nat.succ_mul]; omega

/-- no additional costs, no changes: the total is the chosen base -/
theorem total_plain (base : Cost) : total base [] 0 0 = base := by
  simp [total, addAll, totalCost]

end CR

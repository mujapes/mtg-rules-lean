/-!
# 701.38 vote
701.38a players vote in turn order from a specified player; 701.38d a player with several votes
casts them all at their own place in the order. Ballot = (player, choice) list in casting order.
-/
namespace CR.Vote

/-- turn order starting from player `s` (players 0..n-1) -/
def order (n s : Nat) : List Nat := (List.range n).map fun i => (s + i) % n

/-- each player's votes, contiguous at their place (701.38d); `votes p` = list of p's choices -/
def ballot (n s : Nat) (votes : Nat → List Nat) : List (Nat × Nat) :=
  (order n s).flatMap fun p => (votes p).map (p, ·)

def tally (b : List (Nat × Nat)) (c : Nat) : Nat := (b.filter (·.2 == c)).length

theorem order_length (n s : Nat) : (order n s).length = n := by simp [order]

theorem order_first (n s : Nat) (h : 0 < n) (hs : s < n) : (order n s).head? = some s := by
  cases n with | zero => omega | succ k => simp [order, List.range_succ_eq_map, Nat.mod_eq_of_lt hs]

/-- total votes = sum of everyone's votes -/
theorem ballot_length (n s : Nat) (votes : Nat → List Nat) :
    (ballot n s votes).length = ((order n s).map fun p => (votes p).length).sum := by
  simp [ballot, List.length_flatMap]

/-- one vote each: the ballot has exactly n votes -/
theorem one_each (n s : Nat) (votes : Nat → List Nat) (h : ∀ p, (votes p).length = 1) :
    (ballot n s votes).length = n := by
  have k : ∀ l : List Nat, (l.map fun p => (votes p).length).sum = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => rw [List.map_cons, List.sum_cons, ih, h, List.length_cons]; omega
  rw [ballot_length, k, order_length]
end CR.Vote

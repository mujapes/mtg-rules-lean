/-!
# 122 Counters: moving (122.5), "the Nth counter" (122.7), "put its counters on" (122.8, 122.9)

Counters of one name are interchangeable (122.1), so the counters in the game are a count per
(object, kind): `Board`.

* 122.5  to move a counter = remove it from the first object AND put it on the second; if either
         half is impossible (same object, no such counter, the second can't have it, either object
         no longer in the expected zone) nothing is removed and nothing is put.
* 122.7  "the Nth counter is put on": triggers when a put takes the count from below N to N or more.
* 122.8/122.9  "put its counters on [another object]" after the first left the battlefield / was
         sacrificed as a cost: not a move; the same number of each (named) kind is PUT on the second.
(122.2 counters cease on a zone change: CardTypesP2.reborn_new / MarkerPersist; 122.3, 122.4:
SBAP1 704.5q/r; 122.1c/d/h: CounterGuard.)
-/
namespace CR.Ctr

/-- count of counters of kind k on object o -/
abbrev Board := Nat → Nat → Nat

def put (b : Board) (o k n : Nat) : Board :=
  fun o' k' => if o' = o ∧ k' = k then b o' k' + n else b o' k'

def remove (b : Board) (o k n : Nat) : Board :=
  fun o' k' => if o' = o ∧ k' = k then b o' k' - n else b o' k'

/-- what the move depends on besides the counts -/
structure Ctx where
  inZone : Nat → Bool          -- the object is still in the zone the effect expects
  canHave : Nat → Nat → Bool   -- counters of this kind can be put on the object

/-- 122.5: both halves are possible -/
def canMove (x : Ctx) (b : Board) (a c k : Nat) : Bool :=
  a != c && decide (0 < b a k) && x.canHave c k && x.inZone a && x.inZone c

/-- 122.5: move one counter of kind k from a to c -/
def move (x : Ctx) (b : Board) (a c k : Nat) : Board :=
  if canMove x b a c k then put (remove b a k 1) c k 1 else b

/-! ## 122.5 -/

/-- the four listed failures: nothing is removed and nothing is put -/
theorem move_same (x : Ctx) (b : Board) (a k : Nat) : move x b a a k = b := by
  simp [move, canMove]

theorem move_no_counter (x : Ctx) (b : Board) (a c k : Nat) (h : b a k = 0) : move x b a c k = b := by
  simp [move, canMove, h]

theorem move_cant_have (x : Ctx) (b : Board) (a c k : Nat) (h : x.canHave c k = false) :
    move x b a c k = b := by
  simp [move, canMove, h]

theorem move_gone (x : Ctx) (b : Board) (a c k : Nat) (h : x.inZone a = false ∨ x.inZone c = false) :
    move x b a c k = b := by
  cases h with
  | inl h => simp [move, canMove, h]
  | inr h => simp [move, canMove, h]

/-- a possible move: one fewer on the first object, one more on the second -/
theorem move_ok (x : Ctx) (b : Board) (a c k : Nat) (h : canMove x b a c k = true) :
    move x b a c k a k = b a k - 1 ∧ move x b a c k c k = b c k + 1 := by
  have hne : a ≠ c := by
    intro e; simp [canMove, e] at h
  have hne' : c ≠ a := fun e => hne e.symm
  simp [move, h, put, remove, hne, hne']

/-- all or nothing: either the board is untouched, or both halves happened -/
theorem move_all_or_nothing (x : Ctx) (b : Board) (a c k : Nat) :
    move x b a c k = b ∨
    (move x b a c k a k + 1 = b a k ∧ move x b a c k c k = b c k + 1) := by
  cases h : canMove x b a c k with
  | false => exact Or.inl (by simp [move, h])
  | true =>
    have hpos : 0 < b a k := by
      simp only [canMove, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
    have := move_ok x b a c k h
    exact Or.inr ⟨by omega, this.2⟩

/-- no counter is made or lost by a move, whether it happens or not -/
theorem move_conserve (x : Ctx) (b : Board) (a c k : Nat) :
    move x b a c k a k + move x b a c k c k = b a k + b c k := by
  cases move_all_or_nothing x b a c k with
  | inl h => rw [h]
  | inr h => omega

/-- every other object and every other kind is untouched -/
theorem move_others (x : Ctx) (b : Board) (a c k o j : Nat) (h : j ≠ k ∨ (o ≠ a ∧ o ≠ c)) :
    move x b a c k o j = b o j := by
  unfold move
  split
  · cases h with
    | inl h => simp [put, remove, h]
    | inr h => simp [put, remove, h.1, h.2]
  · rfl

/-! ## 122.7 "the Nth counter" -/

/-- a put that takes the count from `before` to `after`: does "the Nth counter" trigger? -/
def nth (N before after : Nat) : Bool := decide (before < N) && decide (N ≤ after)

/-- several counters put at once trigger it once, if they cross N (not once per counter) -/
theorem nth_put (N before n : Nat) : nth N before (before + n) = true ↔ before < N ∧ N ≤ before + n := by
  simp [nth]

/-- the object already had N or more: no trigger, whatever is added -/
theorem nth_already (N before after : Nat) (h : N ≤ before) : nth N before after = false := by
  simp [nth]; omega

/-- putting no counter never triggers -/
theorem nth_zero (N before : Nat) : nth N before before = false := by
  simp [nth]

/-- how many of a run of puts (n₁, n₂, ... counters, in order, starting from s) trigger -/
def crossings (N : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | s, n :: ns => (if nth N s (s + n) then 1 else 0) + crossings N (s + n) ns

def sum : List Nat → Nat
  | [] => 0
  | n :: ns => n + sum ns

/-- over any run of puts the ability triggers at most once, and exactly once iff the run takes
the object from fewer than N to N or more (counters only being added) -/
theorem crossings_once (N s : Nat) (l : List Nat) :
    crossings N s l ≤ 1 ∧ (crossings N s l = 1 ↔ (s < N ∧ N ≤ s + sum l)) := by
  induction l generalizing s with
  | nil => simp only [crossings, sum]; omega
  | cons n ns ih =>
    have ⟨i1, i2⟩ := ih (s + n)
    simp only [crossings, sum]
    by_cases h1 : nth N s (s + n) = true
    · have h1' := (nth_put N s n).mp h1
      rw [if_pos h1]; omega
    · have h1' : ¬ (s < N ∧ N ≤ s + n) := fun h => h1 ((nth_put N s n).mpr h)
      rw [if_neg h1]; omega

/-- after counters were removed to below N again, the next crossing triggers again -/
theorem nth_again (N before n : Nat) (h1 : before < N) (h2 : N ≤ before + n) :
    nth N before (before + n) = true := (nth_put N before n).mpr ⟨h1, h2⟩

/-! ## 122.8 / 122.9 "put its counters on [another object]" -/

/-- had k = the counters the first object had (last known, it has left / was sacrificed);
only: the kinds the ability names (all kinds if it names none) -/
def putSame (b : Board) (had : Nat → Nat) (only : Nat → Bool) (dst : Nat) : Board :=
  fun o k => if o = dst ∧ only k then b o k + had k else b o k

/-- the second object gets the same number of each named kind -/
theorem putSame_dst (b : Board) (had : Nat → Nat) (only : Nat → Bool) (dst k : Nat) :
    putSame b had only dst dst k = b dst k + (if only k then had k else 0) := by
  simp only [putSame, true_and]; split <;> simp

/-- all kinds when none is named -/
theorem putSame_all (b : Board) (had : Nat → Nat) (dst k : Nat) :
    putSame b had (fun _ => true) dst dst k = b dst k + had k := by
  simp [putSame]

/-- it is not a move: nothing is removed from anything -/
theorem putSame_mono (b : Board) (had : Nat → Nat) (only : Nat → Bool) (dst o k : Nat) :
    b o k ≤ putSame b had only dst o k := by
  simp only [putSame]; split <;> omega

theorem putSame_others (b : Board) (had : Nat → Nat) (only : Nat → Bool) (dst o k : Nat) (h : o ≠ dst) :
    putSame b had only dst o k = b o k := by
  simp [putSame, h]

/-- why the rule exists: the first object is gone, so a 122.5 move would do nothing, while
putting the same number still gives the second object its counters -/
theorem put_where_move_fails (x : Ctx) (b : Board) (a c k : Nat) (hgone : x.inZone a = false)
    (had : Nat → Nat) :
    move x b a c k = b ∧ putSame b had (fun _ => true) c c k = b c k + had k :=
  ⟨move_gone x b a c k (Or.inl hgone), putSame_all b had c k⟩

/-- a kind the ability does not name is not placed -/
theorem putSame_unnamed (b : Board) (had : Nat → Nat) (only : Nat → Bool) (dst o k : Nat)
    (h : only k = false) : putSame b had only dst o k = b o k := by
  simp [putSame, h]

end CR.Ctr

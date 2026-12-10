/-!
# Ordered zones: several objects arriving at once (401.4, 401.7, 404.1, 404.3, 405.2, 405.3)

Library, graveyard and stack are ordered piles (top = head of the list).

* 401.4  two or more cards put in a specific position of a library at the same time: their owner
         arranges them in any order. 404.3: the same for one graveyard.
* 401.2 / 404.2  the cards already in the pile keep their order.
* 401.7  "Nth from the top" with fewer than N cards in the library: the bottom.
* 404.1  a card put into a graveyard goes on top.
* 405.2  an object put on the stack goes on top of everything already there.
* 405.3  objects put on the stack at the same time: the active player's lowest, then each other
         player's in APNAP order; each player orders their own.
The arrangement is an input (the owner's choice); the rules say which inputs are legal (any
permutation of the arriving cards) and where the block lands.
-/
namespace CR.Pile

variable {α : Type}

/-- the pile after the block `arr` (already arranged, top first) lands with `pos` cards above it -/
def putAt (pile : List α) (pos : Nat) (arr : List α) : List α :=
  pile.take pos ++ arr ++ pile.drop pos

/-- 401.4/404.3: a legal arrangement of the arriving cards `cs` = any order of exactly those cards -/
def legalArr (cs arr : List α) : Prop := arr.Perm cs

/-! ## 401.4 / 404.3 -/

/-- every order is allowed -/
theorem any_order (cs arr : List α) (h : arr.Perm cs) : legalArr cs arr := h

/-- the order the cards arrived in is itself legal: a choice always exists -/
theorem arrival_order_legal (cs : List α) : legalArr cs cs := List.Perm.refl cs

/-- no card is made or lost: the new pile is the old pile plus the arriving cards -/
theorem putAt_perm (pile cs arr : List α) (pos : Nat) (h : legalArr cs arr) :
    (putAt pile pos arr).Perm (cs ++ pile) := by
  have h1 : (pile.take pos ++ arr ++ pile.drop pos).Perm (arr ++ pile.take pos ++ pile.drop pos) :=
    List.Perm.append_right _ List.perm_append_comm
  rw [List.append_assoc arr, List.take_append_drop] at h1
  exact h1.trans (List.Perm.append_right pile h)

theorem putAt_length (pile arr : List α) (pos : Nat) :
    (putAt pile pos arr).length = pile.length + arr.length := by
  have := List.take_append_drop pos pile
  have h2 : (pile.take pos).length + (pile.drop pos).length = pile.length := by
    rw [← List.length_append, this]
  simp only [putAt, List.length_append]; omega

/-- 401.2 / 404.2: the cards already there keep their relative order, whatever arrives and however
it is arranged -/
theorem putAt_keeps_order (pile arr : List α) (pos : Nat) : pile.Sublist (putAt pile pos arr) := by
  have h : (pile.take pos ++ pile.drop pos).Sublist (pile.take pos ++ arr ++ pile.drop pos) :=
    List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)
  rwa [List.take_append_drop] at h

/-- the arriving cards stay together, in the owner's order -/
theorem putAt_block (pile arr : List α) (pos : Nat) : arr.Sublist (putAt pile pos arr) := by
  unfold putAt
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

/-- on top / on the bottom -/
theorem putAt_top (pile arr : List α) : putAt pile 0 arr = arr ++ pile := by simp [putAt]

theorem putAt_bottom (pile arr : List α) : putAt pile pile.length arr = pile ++ arr := by
  simp [putAt]

/-- one card: nothing to arrange -/
theorem one_card (c : α) (arr : List α) (h : legalArr [c] arr) : arr = [c] :=
  List.perm_singleton.mp h

/-- the two orders of two cards are both legal, and give different piles when the cards differ:
the choice is real -/
theorem two_cards (pile : List α) (a b : α) (pos : Nat) (hab : a ≠ b) :
    legalArr [a, b] [a, b] ∧ legalArr [a, b] [b, a] ∧
    putAt pile pos [a, b] ≠ putAt pile pos [b, a] := by
  refine ⟨List.Perm.refl _, List.Perm.swap a b [], ?_⟩
  intro e
  simp only [putAt, List.append_assoc, List.append_cancel_left_eq] at e
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  exact hab e.1

/-! ## 401.7 "Nth from the top" -/

/-- put c Nth from the top (N ≥ 1: N = 1 is the top) -/
def nthFromTop (pile : List α) (n : Nat) (c : α) : List α := putAt pile (n - 1) [c]

/-- fewer than N cards: the card goes to the bottom -/
theorem nth_short (pile : List α) (n : Nat) (c : α) (h : pile.length < n) :
    nthFromTop pile n c = pile ++ [c] := by
  have h1 : pile.length ≤ n - 1 := by omega
  simp [nthFromTop, putAt, List.take_of_length_le h1, List.drop_of_length_le h1]

/-- enough cards: exactly N-1 cards are above it, and the others keep their order around it -/
theorem nth_position (pile : List α) (n : Nat) (c : α) (h : n - 1 ≤ pile.length) :
    ∃ above below, nthFromTop pile n c = above ++ c :: below ∧ above.length = n - 1 ∧
      above ++ below = pile := by
  refine ⟨pile.take (n - 1), pile.drop (n - 1), ?_, ?_, List.take_append_drop _ _⟩
  · simp [nthFromTop, putAt]
  · simp [List.length_take, Nat.min_eq_left h]

theorem nth_first (pile : List α) (c : α) : nthFromTop pile 1 c = c :: pile := by
  simp [nthFromTop, putAt]

/-! ## 404.1 graveyard, 405.2 stack: on top -/

/-- 404.1 / 405.2: one object put into a graveyard / onto the stack -/
def onTop (pile : List α) (c : α) : List α := c :: pile

theorem onTop_is_putAt (pile : List α) (c : α) : onTop pile c = putAt pile 0 [c] := by
  simp [onTop, putAt]

/-- 405.2: everything already there is underneath, in the same order -/
theorem onTop_rest (pile : List α) (c : α) : (onTop pile c).tail = pile := rfl

/-- 405.5 with 405.2: the last-added object is the one on top -/
theorem onTop_head (pile : List α) (c : α) : (onTop pile c).head? = some c := rfl

/-! ## 405.3 several objects onto the stack at once -/

/-- groups: each player's objects in that player's chosen order (top first), the players in APNAP
order (active player first). The active player's block is lowest, the last player's on top. -/
def pushAll (stack : List α) (groups : List (List α)) : List α :=
  groups.reverse.flatten ++ stack

/-- 405.2: all of them land on top of what was already on the stack -/
theorem pushAll_old (stack : List α) (groups : List (List α)) :
    ∃ new, pushAll stack groups = new ++ stack ∧ new.Perm groups.flatten := by
  refine ⟨groups.reverse.flatten, rfl, ?_⟩
  induction groups with
  | nil => simp
  | cons g gs ih =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact List.perm_append_comm.trans (List.Perm.append_left g ih)

/-- the active player's objects are the lowest of the new ones: directly on the old stack -/
theorem pushAll_ap_lowest (stack ap : List α) (rest : List (List α)) :
    pushAll stack (ap :: rest) = rest.reverse.flatten ++ (ap ++ stack) := by
  simp [pushAll]

/-- the last player in APNAP order has their objects on top (they resolve first, 405.5) -/
theorem pushAll_last_top (stack last : List α) (init : List (List α)) :
    pushAll stack (init ++ [last]) = last ++ pushAll stack init := by
  simp [pushAll]

/-- each player's own order is kept as chosen -/
theorem pushAll_own_order (stack g : List α) (groups : List (List α)) (h : g ∈ groups) :
    g.Sublist (pushAll stack groups) := by
  unfold pushAll
  exact (List.sublist_flatten_of_mem (List.mem_reverse.mpr h)).trans (List.sublist_append_left _ _)

/-- a player with nothing to put changes nothing -/
theorem pushAll_empty_group (stack : List α) (a b : List (List α)) :
    pushAll stack (a ++ [] :: b) = pushAll stack (a ++ b) := by
  simp [pushAll]

/-- one object: the plain 405.2 rule -/
theorem pushAll_one (stack : List α) (c : α) : pushAll stack [[c]] = onTop stack c := by
  simp [pushAll, onTop]

end CR.Pile

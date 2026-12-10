/-!
# 705 Flipping a coin

* 705.1  a flip has two outcomes, heads or tails (any two-outcome method of equal likelihood may
         stand in for the coin): `Side`; the outcome is an input of the game (`Flip.actual`), so
         every theorem here holds for both outcomes.
* 705.2  two kinds of instruction (`Kind`): one that cares only about heads/tails (no player wins
         or loses), and every other one, where the flipping player calls a side and wins iff the
         call matches the result. Only the flipping player wins or loses.
* 705.3  an effect may state the result and/or the winner (`Fix`); the stated values replace the
         actual ones, and a stated winner applies even to a flip that could not otherwise be won
         (ruling, Edgar, King of Figaro: "can cause you to win coin flips that would ordinarily
         have no winner").
* per-flip replacement ("flip two, ignore one", ruling Krark's Thumb): applied to each flip of an
  instruction separately; an ignored flip never happened (706.6 by analogy, HOLES-FILLED 60).
-/
namespace CR.Coin

inductive Side where
  | heads | tails
deriving DecidableEq, Repr

def Side.other : Side → Side
  | .heads => .tails
  | .tails => .heads

/-- 705.2: what the instruction cares about -/
inductive Kind where
  | sides   -- heads or tails only: nobody wins or loses
  | call    -- the flipping player calls a side
deriving DecidableEq, Repr

/-- 705.3: what effects state about this flip (none = nothing stated) -/
structure Fix where
  side : Option Side := none   -- "has a certain result"
  win  : Option Bool := none   -- the flipping player wins (true) / loses (false) this flip

structure Flip where
  kind : Kind
  flipper : Nat
  call : Side      -- the flipper's call (read only for Kind.call)
  actual : Side    -- how the coin landed

/-- the result the game uses (705.3: a stated result replaces the actual one) -/
def side (f : Flip) (x : Fix) : Side := x.side.getD f.actual

/-- 705.2/705.3: did the flipper win? `none` = this flip has no winner or loser -/
def won (f : Flip) (x : Fix) : Option Bool :=
  match x.win with
  | some w => some w
  | none =>
    match f.kind with
    | .sides => none
    | .call => some (f.call == side f x)

/-- 705.2 last sentence: player p's standing in the flip; only the flipper has one -/
def wonBy (f : Flip) (x : Fix) (p : Nat) : Option Bool :=
  if p = f.flipper then won f x else none

/-! ## 705.1: two outcomes -/

theorem two_outcomes (s : Side) : s = .heads ∨ s = .tails := by cases s <;> simp

theorem other_ne (s : Side) : s.other ≠ s := by cases s <;> simp [Side.other]

theorem other_other (s : Side) : s.other.other = s := by cases s <;> rfl

/-! ## 705.2 -/

/-- a heads/tails flip has no winner or loser, however it lands and whatever was "called" -/
theorem sides_no_winner (f : Flip) (x : Fix) (hk : f.kind = .sides) (hx : x.win = none) :
    won f x = none := by
  simp [won, hk, hx]

/-- every called flip is decided: the flipper wins or loses it -/
theorem call_decided (f : Flip) (x : Fix) (hk : f.kind = .call) : (won f x).isSome = true := by
  unfold won
  cases x.win <;> simp [hk]

/-- a called flip with no stated winner is won exactly when the call matches the result -/
theorem call_win_iff (f : Flip) (x : Fix) (hk : f.kind = .call) (hx : x.win = none) :
    won f x = some true ↔ f.call = side f x := by
  simp [won, hk, hx]

/-- ... and lost exactly when it does not -/
theorem call_lose_iff (f : Flip) (x : Fix) (hk : f.kind = .call) (hx : x.win = none) :
    won f x = some false ↔ f.call ≠ side f x := by
  simp [won, hk, hx]

/-- 705.1 equal likelihood, as far as a rule can say it: with nothing stated, exactly one of the
two outcomes wins a called flip (whatever the call) -/
theorem one_outcome_wins (f : Flip) (hk : f.kind = .call) :
    won { f with actual := f.call } {} = some true ∧
    won { f with actual := f.call.other } {} = some false := by
  have h := other_ne f.call
  refine ⟨by simp [won, side, hk], ?_⟩
  simp only [won, side, hk, Option.getD_none]
  cases hc : f.call <;> simp [Side.other]

/-- only the flipping player wins or loses -/
theorem others_not_involved (f : Flip) (x : Fix) (p : Nat) (hp : p ≠ f.flipper) :
    wonBy f x p = none := by
  simp [wonBy, hp]

theorem flipper_standing (f : Flip) (x : Fix) : wonBy f x f.flipper = won f x := by
  simp [wonBy]

/-! ## 705.3 -/

/-- a stated result is used whatever the coin shows -/
theorem stated_side (f : Flip) (x : Fix) (s : Side) (hs : x.side = some s) : side f x = s := by
  simp [side, hs]

/-- the actual landing is ignored once a result is stated -/
theorem stated_side_ignores_actual (f : Flip) (x : Fix) (s a : Side) (hs : x.side = some s) :
    side { f with actual := a } x = side f x := by
  simp [side, hs]

/-- nothing stated: the game uses the actual result -/
theorem plain_side (f : Flip) : side f {} = f.actual := rfl

/-- a stated winner decides the flip whatever its kind, call and landing: this is how a flip
"that couldn't otherwise be won" is won -/
theorem stated_win (f : Flip) (x : Fix) (w : Bool) (hw : x.win = some w) : won f x = some w := by
  simp [won, hw]

theorem stated_win_unwinnable (f : Flip) (x : Fix) (hk : f.kind = .sides) (hw : x.win = some true) :
    won f x = some true ∧ won f { x with win := none } = none := by
  simp [won, hw, hk]

/-- a stated result (without a stated winner) decides a called flip by the call alone -/
theorem stated_side_call (f : Flip) (s : Side) (hk : f.kind = .call) :
    won f { side := some s } = some (f.call == s) := by
  simp [won, side, hk]

/-! ## Per-flip replacement: "flip two coins and ignore one" (ruling, Krark's Thumb)

"If an effect tells you to flip two coins, you don't flip four coins and ignore any two; you flip
two coins, flip two coins, and then ignore one flip from each pair of flips." A replacement that
applies to a single flip is applied to each flip of the instruction on its own. -/

/-- one replaced flip: both landings and the flipper's choice of the one to keep -/
structure Pair where
  a : Side
  b : Side
  keepB : Bool

def Pair.kept (p : Pair) : Side := if p.keepB then p.b else p.a
def Pair.ignored (p : Pair) : Side := if p.keepB then p.a else p.b

/-- the instruction's flips after the replacement: one kept result per original flip -/
def replEach (ps : List Pair) : List Side := ps.map Pair.kept

/-- n flips stay n flips (n pairs, one ignored in each): not 2n flips with any n ignored -/
theorem replEach_length (ps : List Pair) : (replEach ps).length = ps.length := by
  simp [replEach]

/-- the kept result of each pair is one of that pair's two landings -/
theorem kept_from_pair (p : Pair) : p.kept = p.a ∨ p.kept = p.b := by
  unfold Pair.kept; cases p.keepB <;> simp

/-- the flipper can always keep a wanted side that either coin of the pair shows -/
theorem can_keep (a b want : Side) (h : a = want ∨ b = want) :
    ∃ k, (Pair.mk a b k).kept = want := by
  cases h with
  | inl h => exact ⟨false, by simp [Pair.kept, h]⟩
  | inr h => exact ⟨true, by simp [Pair.kept, h]⟩

/-- an ignored flip never happened (HOLES-FILLED 60): the flip the game sees, and so who won,
depends only on the kept landing -/
theorem ignored_irrelevant (f : Flip) (x : Fix) (p q : Pair) (h : p.kept = q.kept) :
    won { f with actual := p.kept } x = won { f with actual := q.kept } x := by
  rw [h]

end CR.Coin

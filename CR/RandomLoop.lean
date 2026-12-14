import CR.GameValidP3
import CR.DieRoll
import CR.CoinFlip
/-!
# 705 coin flips and 706 die rolls as inputs of the game loop (GAPS 306, R13)

R13 puts the results of random events into the real `Game`: `Game.dieO n s` is the natural result
of the n-th random event of the game if it is a roll of an s-sided die, `Game.coinO n` the result of
the n-th if it is a flip, and `Game.nRand` counts the events so far. Like `Game.rnd` (shuffles) and
`Game.picks` (choices) they are inputs: every theorem below holds for every value of them.
The effect language reads them through the general constructor `EffI.look` (read a number from the
game, continue with it); `roll` / `flip` below are effects built from it plus a bookkeeping step
(`EffI.book`) that advances the counter, so every whole-game theorem proven for the effect
language (validity, seats, outside zone, ...) covers rolls and flips unchanged.

* 706.1a the natural result of an N-sided die is one of 1..N: `DieOK` (a property of the input,
         assumed where needed, never built in).
* 706.2  the natural result is read before modifiers; modifiers are Die.result's business.
* 705.1  a flip has two outcomes: `side`.
* 706/705 two random events of one resolution read two different inputs (n and n+1): a second
         roll is never forced to repeat the first.
-/
namespace CR.RandomLoop
open CR CR.Gm CR.GameValid

/-- one random event happened: the counter advances (bookkeeping only) -/
def bump (g : Game) : Game := { g with nRand := g.nRand + 1 }

theorem bump_book : BookOnly bump := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- the natural result the next s-sided roll gives -/
def face (s : Nat) (g : Game) : Nat := g.dieO g.nRand s

/-- 706: roll an s-sided die and go on with its natural result -/
def roll (s : Nat) (k : Nat → EffI) : EffI := .look (face s) (fun r => .seq (.book bump bump_book) (k r))

/-- 706.2: read the applicable signed modifiers before advancing the roll counter. -/
def rollWithModifiers (sides : Nat) (modifiers : Game → List Int) (k : Int → EffI) : EffI :=
  .look (fun g => (Die.total (modifiers g)).toNat) fun positive =>
    .look (fun g => (-(Die.total (modifiers g))).toNat) fun negative =>
      roll sides fun natural => k ((natural : Int) + (positive : Int) - (negative : Int))

/-- 705.1: the side the next flip shows (true = heads) -/
def coin (g : Game) : Nat := if g.coinO g.nRand then 1 else 0

def side (n : Nat) : Coin.Side := if n = 1 then .heads else .tails

/-- 705: flip a coin and go on with the side it shows -/
def flip (k : Coin.Side → EffI) : EffI := .look coin (fun c => .seq (.book bump bump_book) (k (side c)))

def coinOutcomeTag : Nat := 139

private def sideCode : Coin.Side → Nat
  | .heads => 1
  | .tails => 0

private def standingCode : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def standing : Nat → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

/-- The call is read from the flipper's choice. A stated side or standing
is applied before the effect receives the outcome. -/
def flipOutcome (kind : Coin.Kind) (player choice : Nat) (fixed : Game → Coin.Fix)
    (g : Game) : Coin.Side × Option Bool :=
  let input : Coin.Flip :=
    { kind, flipper := player, call := side (g.picks (player, choice)), actual := side (coin g) }
  let correction := fixed g
  (Coin.side input correction, Coin.won input correction)

def coinOutcomeEvent (player : Nat) (result : Coin.Side) (won : Option Bool) : Event :=
  .ext coinOutcomeTag [(player : Int), (sideCode result : Int), (standingCode won : Int)]

def recordCoinOutcome (player : Nat) (result : Coin.Side) (won : Option Bool) (g : Game) : Game :=
  { bump g with evs := g.evs ++ [coinOutcomeEvent player result won] }

def flipFor (kind : Coin.Kind) (player choice : Nat) (fixed : Game → Coin.Fix)
    (next : Coin.Side → Option Bool → EffI) : EffI :=
  .look (fun g => sideCode (flipOutcome kind player choice fixed g).1) fun result =>
    .look (fun g => standingCode (flipOutcome kind player choice fixed g).2) fun won =>
      .seq (.book (recordCoinOutcome player (side result) (standing won))
        (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)) (next (side result) (standing won))

theorem flipFor_run (kind : Coin.Kind) (player choice : Nat) (fixed : Game → Coin.Fix)
    (next : Coin.Side → Option Bool → EffI) (g : Game) :
    let (result, won) := flipOutcome kind player choice fixed g
    (flipFor kind player choice fixed next).run g = (next result won).run (recordCoinOutcome player result won g) := by
  simp only [flipFor, EffI.run]
  cases (flipOutcome kind player choice fixed g).1 <;> cases (flipOutcome kind player choice fixed g).2 with
  | none => rfl
  | some b => cases b <;> rfl

/-- Standing in this flip belongs only to the flipper. -/
def standingFrom (player : Nat) : Event → Option Bool
  | .ext tag [who, _, won] =>
    if tag == coinOutcomeTag && who == (player : Int) then standing won.toNat else none
  | _ => none

theorem other_player_no_standing (flipper player : Nat) (result : Coin.Side) (won : Option Bool)
    (other : player ≠ flipper) : standingFrom player (coinOutcomeEvent flipper result won) = none := by
  have distinct : (flipper : Int) ≠ (player : Int) := fun h => other (Int.ofNat.inj h).symm
  simp [standingFrom, coinOutcomeEvent, distinct]

/-- 706.1a: the input gives every s-sided roll a face 1..s -/
def DieOK (g : Game) : Prop := ∀ n s, 0 < s → Die.natOK s (g.dieO n s)

/-! ## Theorems (all games, all inputs) -/

/-- a roll runs its continuation on the input's natural result, with the counter advanced -/
theorem roll_run (s : Nat) (k : Nat → EffI) (g : Game) :
    (roll s k).run g = (k (g.dieO g.nRand s)).run (bump g) := rfl

/-- 705: likewise for a flip -/
theorem flip_run (k : Coin.Side → EffI) (g : Game) :
    (flip k).run g = (k (side (coin g))).run (bump g) := rfl

/-- 706.1a: with a die-respecting input, the natural result is a face of the die -/
theorem roll_face (g : Game) (h : DieOK g) (s : Nat) (hs : 0 < s) : Die.natOK s (face s g) := h _ _ hs

/-- 705.1: exactly two outcomes -/
theorem flip_two (g : Game) : side (coin g) = .heads ∨ side (coin g) = .tails := Coin.two_outcomes _

/-- a flip shows heads exactly when the input says heads -/
theorem flip_heads (g : Game) : side (coin g) = .heads ↔ g.coinO g.nRand = true := by
  unfold side coin; cases g.coinO g.nRand <;> simp

/-- bookkeeping only: a roll changes nothing in the game but the counter -/
theorem bump_keeps (g : Game) : (bump g).objs = g.objs ∧ (bump g).pls = g.pls ∧ (bump g).dieO = g.dieO ∧
    (bump g).coinO = g.coinO ∧ (bump g).nRand = g.nRand + 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- two rolls in a row read two different inputs (the n-th and the n+1-th): independent events -/
theorem two_rolls (s s' : Nat) (k : Nat → Nat → EffI) (g : Game) :
    (roll s (fun a => roll s' (fun b => k a b))).run g =
      (k (g.dieO g.nRand s) (g.dieO (g.nRand + 1) s')).run (bump (bump g)) := rfl

/-- 706.2 on the loop: modifiers are applied to the natural result the input gave -/
theorem roll_result (s : Nat) (ms : List Int) (g : Game) :
    Die.result { sides := s, nat := face s g, mods := ms } = (g.dieO g.nRand s : Int) + Die.total ms := rfl

theorem rollWithModifiers_run (sides : Nat) (modifiers : Game → List Int)
    (k : Int → EffI) (g : Game) :
    (rollWithModifiers sides modifiers k).run g =
      (k (Die.result { sides, nat := face sides g, mods := modifiers g })).run (bump g) := by
  have signed : ((Die.total (modifiers g)).toNat : Int) -
      ((-(Die.total (modifiers g))).toNat : Int) = Die.total (modifiers g) := by
    cases h : Die.total (modifiers g) <;> simp <;> omega
  simp only [rollWithModifiers, EffI.run, roll, Die.result, Int.add_sub_assoc, signed]

/-- whatever the input, a roll keeps every game valid (it is an effect of the language) -/
theorem roll_valid (s : Nat) (k : Nat → EffI) (g : Game) (h : Valid12 g) : Valid12 ((roll s k).run g) :=
  EffI.valid _ g h

/-- Change only the next die result for the specified die size. This
constructs a witness for one branch of the nondeterministic roll relation. -/
def supplyDieFace (g : Game) (sides result : Nat) : Game :=
  { g with dieO := fun n s => if n = g.nRand ∧ s = sides then result else g.dieO n s }

theorem supplyDieFace_legal (g : Game) (sides result : Nat)
    (oracle : DieOK g) (valid : Die.natOK sides result) :
    DieOK (supplyDieFace g sides result) := by
  intro n s positive
  change Die.natOK s (if n = g.nRand ∧ s = sides then result else g.dieO n s)
  split
  · rename_i same
    simpa [same.2] using valid
  · exact oracle n s positive

theorem supplyDieFace_other (g : Game) (sides result n s : Nat)
    (other : n ≠ g.nRand ∨ s ≠ sides) :
    (supplyDieFace g sides result).dieO n s = g.dieO n s := by
  unfold supplyDieFace
  dsimp only
  rw [if_neg]
  exact fun same => other.elim (fun h => h same.1) (fun h => h same.2)

/-- Every legal natural result is realized by a legal input to the normal
die effect, with the continuation receiving that result. -/
theorem roll_realizes_legal_face (g : Game) (oracle : DieOK g) (sides result : Nat)
    (valid : Die.natOK sides result) (k : Nat → EffI) :
    ∃ supplied, DieOK supplied ∧ supplied.nRand = g.nRand ∧
      (roll sides k).run supplied = (k result).run (bump supplied) := by
  refine ⟨supplyDieFace g sides result, supplyDieFace_legal g sides result oracle valid, rfl, ?_⟩
  simp [roll_run, supplyDieFace]

def supplyCoinFace (g : Game) (heads : Bool) : Game :=
  { g with coinO := fun n => if n = g.nRand then heads else g.coinO n }

theorem flip_realizes_either_face (g : Game) (heads : Bool) (k : Coin.Side → EffI) :
    (flip k).run (supplyCoinFace g heads) =
      (k (if heads then .heads else .tails)).run (bump (supplyCoinFace g heads)) := by
  cases heads <;> simp [flip_run, supplyCoinFace, side, coin]

end CR.RandomLoop

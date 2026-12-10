/-!
# 106 Mana: adding mana to a pool (106.1, 106.4–106.6a, 106.8–106.11, 106.13)

* 106.1a/b five colours, six types (the five colours and colourless).
* 106.4  added mana goes into the player's pool; the pool empties at the end of each step and
         phase (the emptying itself in the turn loop: Untap.lean 500.5); the mana is lost.
* 106.5  mana of an undefined type: no mana is produced.
* 106.6  restrictions / riders on mana do not change its type; 106.6a when a replacement effect
         increases the amount, the restriction or rider is on ALL the mana produced (one delayed
         trigger per mana).
* 106.8  hybrid symbol: the player chooses a half; a generic half adds that much colourless.
* 106.9  Phyrexian symbol: one mana of its colour.   106.10 generic: that much colourless.
* 106.11 snow symbol: colourless.
* 106.13 "the mana lost this way" moves from one pool to another with its types.
-/
namespace CR.ManaAdd

/-- 106.1b: the six types of mana -/
inductive MT where
  | W | U | B | R | G | C
deriving DecidableEq, Repr

/-- 106.1a: the five colours -/
def MT.colored : MT → Bool
  | .C => false
  | _ => true

/-- the symbol an effect's mana is "represented by" -/
inductive Sym where
  | typed (t : MT)               -- {W} {U} {B} {R} {G} {C}
  | generic (n : Nat)            -- 106.10
  | hybrid (a b : MT)            -- 106.8, two typed halves
  | twobrid (n : Nat) (c : MT)   -- 106.8, a generic half and a coloured half
  | phyrexian (c : MT)           -- 106.9
  | snow                         -- 106.11
  | undefined                    -- 106.5

abbrev Pool := MT → Nat

def addT (p : Pool) (t : MT) (n : Nat) : Pool := fun x => if x = t then p x + n else p x

/-- 106.4 + 106.8–11: the pool after the effect adds the mana of one symbol; `first` = the
player's choice of half for a hybrid symbol (first half / generic half) -/
def add (p : Pool) (first : Bool) : Sym → Pool
  | .typed t => addT p t 1
  | .generic n => addT p .C n
  | .hybrid a b => addT p (if first then a else b) 1
  | .twobrid n c => if first then addT p .C n else addT p c 1
  | .phyrexian c => addT p c 1
  | .snow => addT p .C 1
  | .undefined => p

/-- how much mana that is -/
def amount (first : Bool) : Sym → Nat
  | .generic n => n
  | .twobrid n _ => if first then n else 1
  | .undefined => 0
  | _ => 1

def size (p : Pool) : Nat := p .W + p .U + p .B + p .R + p .G + p .C

theorem size_addT (p : Pool) (t : MT) (n : Nat) : size (addT p t n) = size p + n := by
  cases t <;> simp [size, addT] <;> omega

/-! ## 106.4 the pool only grows by adding; exactly the stated amount -/

theorem add_size (p : Pool) (first : Bool) (s : Sym) : size (add p first s) = size p + amount first s := by
  cases s with
  | twobrid n c => cases first <;> simp [add, amount, size_addT]
  | undefined => simp [add, amount]
  | _ => simp [add, amount, size_addT]

theorem addT_mono (p : Pool) (t x : MT) (n : Nat) : p x ≤ addT p t n x := by
  simp only [addT]; split <;> omega

/-- adding never removes mana already in the pool -/
theorem add_mono (p : Pool) (first : Bool) (s : Sym) (x : MT) : p x ≤ add p first s x := by
  cases s with
  | twobrid n c => cases first <;> simp only [add, if_true, Bool.false_eq_true, if_false] <;> exact addT_mono _ _ _ _
  | undefined => exact Nat.le_refl _
  | _ => exact addT_mono _ _ _ _

/-! ## 106.5 -/

theorem undefined_no_mana (p : Pool) (first : Bool) : add p first .undefined = p := rfl

/-! ## 106.8–106.11 -/

/-- 106.10: generic → that much colourless, no coloured mana -/
theorem generic_colorless (p : Pool) (first : Bool) (n : Nat) (x : MT) :
    add p first (.generic n) x = if x = .C then p x + n else p x := rfl

/-- 106.11: snow → one colourless -/
theorem snow_colorless (p : Pool) (first : Bool) (x : MT) :
    add p first .snow x = if x = .C then p x + 1 else p x := rfl

/-- 106.9: Phyrexian → one mana of the symbol's colour (never life, never colourless) -/
theorem phyrexian_colour (p : Pool) (first : Bool) (c x : MT) :
    add p first (.phyrexian c) x = if x = c then p x + 1 else p x := rfl

/-- 106.8: hybrid → exactly one mana, of the chosen half -/
theorem hybrid_chosen_half (p : Pool) (first : Bool) (a b : MT) :
    add p first (.hybrid a b) = addT p a 1 ∨ add p first (.hybrid a b) = addT p b 1 := by
  cases first <;> simp [add]

/-- 106.8: a generic half adds its number of colourless mana, the coloured half one of that colour -/
theorem twobrid_halves (p : Pool) (n : Nat) (c : MT) :
    add p true (.twobrid n c) = addT p .C n ∧ add p false (.twobrid n c) = addT p c 1 := by
  simp [add]

/-- a symbol of a single type adds only that type -/
theorem typed_only (p : Pool) (first : Bool) (t x : MT) (h : x ≠ t) : add p first (.typed t) x = p x := by
  simp [add, addT, h]

/-! ## 106.4 emptying, 106.13 moving lost mana -/

def empty : Pool := fun _ => 0

theorem empty_size : size empty = 0 := rfl

/-- 106.13: `a` loses all unspent mana and `b` adds "the mana lost this way" (two players) -/
def drain (a b : Pool) : Pool × Pool := (empty, fun x => b x + a x)

/-- every type arrives as the type it was; nothing is made or lost -/
theorem drain_types (a b : Pool) (x : MT) : (drain a b).2 x = b x + a x ∧ (drain a b).1 x = 0 := ⟨rfl, rfl⟩

theorem drain_total (a b : Pool) : size (drain a b).1 + size (drain a b).2 = size a + size b := by
  simp only [drain, size, empty]; omega

/-- 106.13 "these may be the same player": the pool is emptied and gets the same mana back -/
def drainSelf (a : Pool) : Pool := (drain a empty).2

theorem drainSelf_same (a : Pool) : drainSelf a = a := by
  funext x; simp [drainSelf, drain, empty]

/-! ## 106.6 / 106.6a riders and increased production -/

/-- one unit of produced mana: its type and the restriction/rider of the spell or ability that
produced it (0 = none) -/
structure Unit where
  t : MT
  rider : Nat

/-- an ability producing n mana of type t with rider r, the amount multiplied by replacement
effects (mult = 1: none) -/
def produce (t : MT) (n r mult : Nat) : List Unit := List.replicate (n * mult) ⟨t, r⟩

/-- 106.6a: the rider is on ALL the mana produced, the extra mana included -/
theorem rider_on_all (t : MT) (n r mult : Nat) : ∀ u ∈ produce t n r mult, u.rider = r := by
  intro u hu
  rw [produce, List.mem_replicate] at hu
  rw [hu.2]

/-- 106.6: a rider does not change the mana's type -/
theorem rider_keeps_type (t : MT) (n r mult : Nat) : ∀ u ∈ produce t n r mult, u.t = t := by
  intro u hu
  rw [produce, List.mem_replicate] at hu
  rw [hu.2]

/-- 106.6a: one delayed triggered ability per mana produced (so mult times as many) -/
theorem one_trigger_per_mana (t : MT) (n r mult : Nat) : (produce t n r mult).length = n * mult := by
  simp [produce]

end CR.ManaAdd

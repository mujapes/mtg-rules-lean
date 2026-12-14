import CR.RandomLoop
/-!
# W0 K39: die results tables and fixed coin results on the machine's roll/flip effects
-/
namespace CR.CovW0_K39
open CR CR.Gm CR.GameValid CR.RandomLoop

/-- a results-table row: results lo..hi and the effect for them -/
structure Row where
  lo : Nat
  hi : Nat
  eff : EffI

/-- the effect a result selects: the row whose range holds it (none: nothing) -/
def pick (tbl : List Row) (r : Nat) : EffI :=
  match tbl.find? (fun w => decide (w.lo ≤ r ∧ r ≤ w.hi)) with
  | some w => w.eff
  | none => .prims 0 []

/-- 706.3a: roll an s-sided die and use the result on the table -/
def rollTable (s : Nat) (tbl : List Row) : EffI := roll s (pick tbl)

/-- THEOREM (706.3a): after the roll, the effect of the table row whose range contains the result
happens (on the game with the roll counted); if no row holds the result, nothing else happens -/
theorem table_effect (s : Nat) (tbl : List Row) (g : Game) :
    (∀ w, tbl.find? (fun w => decide (w.lo ≤ g.dieO g.nRand s ∧ g.dieO g.nRand s ≤ w.hi)) = some w →
      w.lo ≤ g.dieO g.nRand s ∧ g.dieO g.nRand s ≤ w.hi ∧
      (rollTable s tbl).run g = w.eff.run (bump g)) ∧
    ((∀ w ∈ tbl, ¬ (w.lo ≤ g.dieO g.nRand s ∧ g.dieO g.nRand s ≤ w.hi)) →
      (rollTable s tbl).run g = bump g) := by
  constructor
  · intro w hw
    have := List.find?_some hw
    simp only [decide_eq_true_eq] at this
    refine ⟨this.1, this.2, ?_⟩
    simp only [rollTable, roll_run, pick, hw]
  · intro hn
    have : tbl.find? (fun w => decide (w.lo ≤ g.dieO g.nRand s ∧ g.dieO g.nRand s ≤ w.hi)) = none := by
      rw [List.find?_eq_none]; intro w hw; simpa using hn w hw
    simp only [rollTable, roll_run, pick, this]; rfl

/-- 705.3: a flip whose result an effect fixes: the stated side is used whatever the coin shows -/
def flipFixed (sd : Coin.Side) (k : Coin.Side → EffI) : EffI := flip (fun _ => k sd)

/-- THEOREM (705.3): with a stated result, the outcome does not depend on the actual flip: any two
games differing only in the coin input give the same result, and the stated side is used -/
theorem fixed_flip (sd : Coin.Side) (k : Coin.Side → EffI) (g : Game) (c : Nat → Bool) :
    (flipFixed sd k).run g = (k sd).run (bump g) ∧
    (flipFixed sd k).run { g with coinO := c } = (k sd).run (bump { g with coinO := c }) := ⟨rfl, rfl⟩

/-- 706.2: roll an s-sided die with modifiers summing to m: the effect uses natural result + m -/
def rollMod (s : Nat) (m : Int) (k : Int → EffI) : EffI := rollWithModifiers s (fun _ => [m]) k

/-- THEOREM (706.2): the natural result is the die's top face (the input's next roll); modifiers
add to or subtract from it, and the effect sees the modified result; the roll is counted once -/
theorem modified_result (s : Nat) (m : Int) (k : Int → EffI) (g : Game) :
    (rollMod s m k).run g = (k ((face s g : Int) + m)).run (bump g) ∧ (bump g).nRand = g.nRand + 1 := by
  refine ⟨?_, rfl⟩
  rw [rollMod, rollWithModifiers_run]
  simp [Die.result, Die.total]
end CR.CovW0_K39

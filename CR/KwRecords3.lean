/-!
# GAP 171 (702.47c): splice adds TEXT to the host spell (layer 3); "this spell" in spliced
text means the host; the spliced card stays in hand.
# GAP 172 (702.47b): splice allowed only if every choice of the spliced text can be made (dry run).
# GAP 173 (702.48c): reduce a cost by a mana COST: each colored symbol removes the same color,
any excess colored and the generic part reduce generic. Never below zero.
# GAP 174 (702.49c): ninjutsu: enters attacking the same defender, never "declared" (no attack triggers).
# GAP 175 (702.50a): epic: delayed trigger stores a snapshot of the spell, copies from it later.
# GAP 176 (702.51b): convoke pays the final cost; each tapped creature pays 1 generic or 1 of its color;
the spell records which creatures convoked it.
-/
namespace CR.KwRecords3

-- 171
def splice (host spliced : List String) : List String := host ++ spliced
theorem splice_keeps_host (h s : List String) : h <+: splice h s := ⟨s, rfl⟩

-- 172
def spliceOK (choicesPossible : List Bool) : Bool := choicesPossible.all id

-- 173: cost as (W,U,B,R,G, generic)
structure C where
  c : List Nat   -- five colored counts
  g : Nat
def reduce (cost by_ : C) : C :=
  let col := (cost.c.zip by_.c).map fun (a, b) => a - b
  let excess := ((cost.c.zip by_.c).map fun (a, b) => b - a).foldr (· + ·) 0
  ⟨col, cost.g - (by_.g + excess)⟩
theorem reduce_generic_le (a b : C) : (reduce a b).g ≤ a.g := by simp [reduce]
example : reduce ⟨[0,0,1,0,0], 3⟩ ⟨[0,0,2,0,0], 1⟩ = ⟨[0,0,0,0,0], 1⟩ := rfl

-- 174
structure Entry where
  attacking : Option Nat
  declared : Bool
def ninjutsu (defender : Nat) : Entry := ⟨some defender, false⟩
theorem ninja_not_declared (d : Nat) : (ninjutsu d).declared = false ∧ (ninjutsu d).attacking = some d := ⟨rfl, rfl⟩

-- 175
structure Delayed (S : Type) where snap : S
def epicCopy {S : Type} (d : Delayed S) (_nowOnStack : Option S) : S := d.snap
theorem epic_from_snapshot {S : Type} (d : Delayed S) (x : Option S) : epicCopy d x = d.snap := rfl

-- 176
def convokePays (creatureColors : List (List Nat)) (needColor : Nat) : Bool :=
  creatureColors.any (·.contains needColor)
def convokedRecord (tapped : List Nat) : List Nat := tapped
theorem convoke_color : convokePays [[2], [0, 4]] 4 = true := rfl
theorem convoke_wrong : convokePays [[2]] 4 = false := rfl

end CR.KwRecords3

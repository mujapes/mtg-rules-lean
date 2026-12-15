import CR.GameValidStackP3
/-!
# "enters with counters" keywords as ONE replacement rule (614.1c): count is read as it enters
* 702.44 sunburst: one +1/+1 (creature) or charge counter per COLOR of mana spent to cast it
* 702.38 amplify N: N per creature card revealed from hand sharing a type
* 702.82 devour N: N per creature sacrificed as it enters
* 702.54 bloodthirst N: N if an opponent was dealt damage this turn
* 702.123 fabricate N: (trigger) N counters OR N 1/1 Servos — choice
* 702.136 riot: +1/+1 counter OR haste — choice
Not cast (e.g. put onto battlefield) => sunburst reads 0 colors (702.44c).
-/
namespace CR.EW

def sunburst (spent : List Nat) : Nat := ((List.range 5).filter (spent.contains ·)).length
def perUnit (n k : Nat) : Nat := n * k
def bloodthirst (n : Nat) (oppDamaged : Bool) : Nat := if oppDamaged then n else 0

theorem sunburst_not_cast : sunburst [] = 0 := rfl
theorem sunburst_le_five (cs : List Nat) : sunburst cs ≤ 5 := by
  have := List.length_filter_le (cs.contains ·) (List.range 5); simpa [sunburst] using this
theorem sunburst_one_color (c : Nat) (k : Nat) (h : c < 5) : sunburst (List.replicate (k+1) c) = 1 := by
  simp [sunburst]; revert h; decide +revert
theorem devour_zero (n : Nat) : perUnit n 0 = 0 := by simp [perUnit]
theorem bloodthirst_none (n : Nat) : bloodthirst n false = 0 := rfl
open CR CR.Gm CR.GameValidStack

theorem paid_colors_recorded (g after : Game) (colors : Nat)
    (fresh : castColorReceipt after.ext g.fresh = none) :
    castColors (recordCastColors g colors after) g.fresh = colors := by
  simp only [castColors, castColorReceipt, recordCastColors] at fresh ⊢
  simp only [beq_iff_eq] at fresh
  simp [fresh]

theorem sunburst_resolving_creature (g : Game) (o : GO) (count : Nat)
    (creature : sunburstCreature o = true) (stack : o.zone = .stack)
    (instances : o.p.kwp.countP (·.1 == sunburstFlag) = count)
    (payment : castColorReceipt g.ext o.p.id = some (castColors g o.p.id, true)) :
    g.entP1 o =
      ((g.ext 91).filter (fun r => r.head? == some ((o.p.id : Nat) : Int))).foldl
        (fun a r => a + (r.getD 2 0).toNat) 0 + bloodthirstCounters g o + count * castColors g o.p.id := by
  simp [Game.entP1, sunburstAmount, creature, stack, instances, payment, Option.filter]

theorem sunburst_resolving_noncreature (g : Game) (o : GO) (count : Nat)
    (creature : sunburstCreature o = false) (stack : o.zone = .stack)
    (instances : o.p.kwp.countP (·.1 == sunburstFlag) = count)
    (payment : castColorReceipt g.ext o.p.id = some (castColors g o.p.id, true)) :
    EntR.sunCharge g.ext o = List.replicate (count * castColors g o.p.id) sunburstChargeKind := by
  simp [EntR.sunCharge, sunburstAmount, creature, stack, instances, payment, Option.filter]

theorem sunburst_additional_instance (ext : Nat → List (List Int)) (o : GO)
    (stack : o.zone = .stack) (colors : Nat) (receipt : castColorReceipt ext o.p.id = some (colors, true)) :
    sunburstAmount ext {o with p := {o.p with kwp := (sunburstFlag, 0) :: o.p.kwp}} =
      sunburstAmount ext o + colors := by
  simp [sunburstAmount, stack, receipt, Option.filter, Nat.add_mul]

end CR.EW

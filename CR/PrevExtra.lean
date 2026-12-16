import CR.Shields
import CR.ReplGame
/-!
# 615.5 / 615.12 / 615.12a prevention shields with an additional effect
A shield may carry an extra effect parameterised by the amount prevented (615.5); it happens
right after the event. With unpreventable damage, applicable shields still apply ONCE each
(615.12a): amount prevented 0, extra effect still happens (615.12).
The extra effect is data `Ex := Nat → E` (amount prevented ↦ effect); returned in shield order.
-/
namespace CR.PrevExtra
open CR.Prev

structure XSh (E : Type) where
  sh : Sh
  ex : Option (Nat → E)

/-- run in the chosen order; returns (dealt, prevented, shields, extra effects in order) -/
def run {E} (u : Bool) : Nat → List (XSh E) → Nat × Nat × List (XSh E) × List E
  | d, [] => (d, 0, [], [])
  | d, x :: xs =>
    let r := apply u d x.sh
    let t := run u r.1 xs
    (t.1, r.2.1 + t.2.1, ⟨r.2.2, x.ex⟩ :: t.2.2.1,
      (match x.ex with | some f => [f r.2.1] | none => []) ++ t.2.2.2)

/-- each shield with an extra effect yields exactly one effect: applied once (615.12a) -/
theorem extras_once {E} (u : Bool) (d : Nat) (xs : List (XSh E)) :
    (run u d xs).2.2.2.length = (xs.filter (·.ex.isSome)).length := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => cases h : x.ex <;> simp [run, h, ih]

/-- 615.12: unpreventable damage still fires every extra effect, each with amount 0 -/
theorem unprev_extras {E} (d : Nat) (xs : List (XSh E)) :
    (run true d xs).2.2.2 = xs.filterMap (fun x => x.ex.map (· 0)) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have h := unprev_full d x.sh
    have h0 : (apply true d x.sh).2.1 = 0 := by cases x.sh <;> simp [apply]
    cases hx : x.ex <;> simp [run, hx, h.1, h0, ih]

/-- dealt + prevented = original, same as plain shields -/
theorem conserve {E} (u : Bool) (d : Nat) (xs : List (XSh E)) : (run u d xs).1 + (run u d xs).2.1 = d := by
  induction xs generalizing d with
  | nil => simp [run]
  | cons x xs ih => simp only [run]; have := ih (apply u d x.sh).1; have := Prev.conserve u d x.sh; omega
/-! ## Additional effects in the replacement-aware resolution path -/

open CR CR.Gm CR.GameValid CR.ReplOne

/-- For an unpreventable event with no competing replacement, applicable
prevention rows still participate in ordering. Their rewrites leave the event
unchanged, and the ordinary damage operation never writes their shields back. -/
def unpreventableExtras (g : Game) (event : REv) : List (Nat × Nat) :=
  if ReplGame.noPrev g event && (cands (ReplGame.effectDamageRows g) event).isEmpty then
    let rows : List (Rep REv) := (g.ext ReplGame.rTag).zipIdx.filterMap fun (data, index) =>
      (ReplGame.parse data).bind fun row =>
        if ReplGame.prevK row event && ReplGame.alive g row && ReplGame.pmatchG g row event &&
            ReplGame.preventionInRange g row event then
          some {
            tag := 3 * index
            tier := ReplGame.tierOf row
            applies := fun _ => true
            rewrite := some }
        else none
    (ReplGame.traceF (ReplGame.pickG g) rows.length rows event).map (fun row => (row.1, 0))
  else []

theorem unpreventableExtras_zero (g : Game) (event : REv) (tag amount : Nat)
    (extra : (tag, amount) ∈ unpreventableExtras g event) : amount = 0 := by
  unfold unpreventableExtras at extra
  split at extra
  · obtain ⟨_, _, same⟩ := List.mem_map.mp extra
    exact (congrArg Prod.snd same).symm
  · simp at extra

/-- Read the applied prevention rows in the order of the replacement
trace, before write-back can remove a spent row. -/
def preventionAmounts (g : Game) (event : REv) : List (Nat × Nat) :=
  let candidates := ReplGame.effectDamageRows g
  let applied := (ReplGame.traceF (ReplGame.pickG g) candidates.length candidates event).filterMap
    fun (tag, before, after) =>
      if ReplGame.prevRowAt g event tag then some (tag, before - after) else none
  applied ++ unpreventableExtras g event

def preventionAftermath (extra : Nat → Nat → EffI) : List Nat → EffI
  | row :: amount :: rest => .seq (extra row amount) (preventionAftermath extra rest)
  | _ => .prims 0 []

private theorem replaceLookN (read : Game → List Nat) (next : List Nat → EffI)
    (n index : Nat) (acc : List Nat) :
    ReplGame.replT (ReplGame.lookN read n index acc next) =
      ReplGame.lookN read n index acc (fun values => ReplGame.replT (next values)) := by
  induction n generalizing index acc with
  | zero => rfl
  | succ n beyond => simp [ReplGame.lookN, ReplGame.replT, beyond]

/-- 615.5: resolve the damage instruction, then run each configured
prevention effect's continuation with its own amount prevented. -/
def damageWithPreventionEffects (source : Nat) (damage : Prim) (extra : Nat → Nat → EffI) : EffI :=
  ReplGame.lookL (fun g => (preventionAmounts g (.prim source damage)).flatMap
    (fun (row, amount) => [row, amount])) fun payments =>
      .seq (.prims source [damage]) (preventionAftermath extra payments)

theorem damageWithPreventionEffects_order (source : Nat) (damage : Prim)
    (extra : Nat → Nat → EffI) (g : Game) :
    let paid := (preventionAmounts g (.prim source damage)).flatMap (fun (row, amount) => [row, amount])
    (ReplGame.replT (damageWithPreventionEffects source damage extra)).run g =
      (ReplGame.replT (preventionAftermath extra paid)).run
        ((ReplGame.replacePrimitive source damage).run g) := by
  dsimp only
  simp only [damageWithPreventionEffects, ReplGame.lookL, ReplGame.replT, replaceLookN, EffI.run]
  rw [ReplGame.lookN_run _ _ _ _ 0 [] (by omega)]
  simp [EffI.run, runPrims]

private def preventionExtraExample : Game :=
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [], pls := [player], fresh := 1, ext := fun tag =>
      if tag = ReplGame.rTag then [[-1, 0, 1, 0, -1, -1, 1, 2, 0, -1, 0]] else [] }

#guard
  let e := damageWithPreventionEffects 7 (.dmgPl 0 3 false) fun row prevented =>
    if row == 0 then .prims 7 [.life 0 (prevented : Int)] else .prims 7 []
  let result := (ReplGame.replT e).run preventionExtraExample
  (result.pls[0]?).any (·.life == 21) &&
    result.evs.reverse.take 2 == [.lifeChg 0 2, .lifeChg 0 (-1)]

#guard
  let shield := [-1, 0, 1, 0, -1, -1, 1, 2, 0, -1, 0]
  let cannotPrevent := [-1, 0, 1, 0, -1, -1, 10, 0, 0, -1, 0]
  let original := { preventionExtraExample with ext := fun tag =>
    if tag = ReplGame.rTag then [shield, cannotPrevent] else [] }
  let e := damageWithPreventionEffects 7 (.dmgPl 0 3 false) fun row prevented =>
    if row == 0 then .prims 7 [.life 0 (1 + (prevented : Int))] else .prims 7 []
  let result := (ReplGame.replT e).run original
  (result.pls[0]?).any (·.life == 18) &&
    result.evs.reverse.take 2 == [.lifeChg 0 1, .lifeChg 0 (-3)] &&
    result.ext ReplGame.rTag == [shield, cannotPrevent]

end CR.PrevExtra

import CR.Shields
import CR.ReplTrace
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

/-- Read the prevention attempts in the ordinary replacement order,
before write-back can remove a spent row. -/
def preventionAmounts (g : Game) (event : REv) : List (Nat × Nat) :=
  let candidates := ReplGame.effectDamageRows g
  let trace := ReplGame.traceF (ReplGame.pickG g) candidates.length candidates event
  (trace.filter (fun row => ReplGame.prevRowAt g event row.1)).map
    (fun (tag, before, after) => (tag, before - after))

theorem unpreventableAttempt_preserves_event (g : Game) (row : ReplGame.RRow) (tag : Nat)
    (event : REv) (attempt : ReplGame.countPreventionAttempts g = true)
    (prevention : ReplGame.prevK row event = true) (unpreventable : ReplGame.noPrev g event = true) :
    (ReplGame.damageRow g tag row).rewrite event = some event := by
  simp only [ReplGame.damageRow, prevention, unpreventable, attempt, Bool.and_self, ite_true]

theorem preventionAmounts_once (g : Game) (event : REv) :
    ((preventionAmounts g event).map Prod.fst).Nodup := by
  let candidates := ReplGame.effectDamageRows g
  let trace := ReplGame.traceF (ReplGame.pickG g) candidates.length candidates event
  have once : (trace.map Prod.fst).Nodup :=
    ReplGame.traceTags_nodup _ _ _ _
  unfold preventionAmounts
  simp only [List.map_map]
  exact (List.filter_sublist.map Prod.fst).nodup once

private def markPreventionAttempts (active : Bool) (g : Game) : Game :=
  { g with ext := fun tag =>
    if tag = ReplGame.preventionAttemptTag then (if active then [[]] else []) else g.ext tag }

private def preventionAttemptScope (active : Bool) : EffI :=
  .book (markPreventionAttempts active) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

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

/-- 615.5 and 615.12: resolve the damage and then run each configured
continuation with the amount that its own row prevented. -/
def damageWithPreventionEffects (source : Nat) (damage : Prim) (extra : Nat → Nat → EffI) : EffI :=
  .seq (preventionAttemptScope true)
    (ReplGame.lookL (fun g => (preventionAmounts g (.prim source damage)).flatMap
      (fun (row, amount) => [row, amount])) fun payments =>
        .seq (.prims source [damage])
          (.seq (preventionAttemptScope false) (preventionAftermath extra payments)))

theorem damageWithPreventionEffects_order (source : Nat) (damage : Prim)
    (extra : Nat → Nat → EffI) (g : Game) :
    let prepared := markPreventionAttempts true g
    let paid := (preventionAmounts prepared (.prim source damage)).flatMap (fun (row, amount) => [row, amount])
    (ReplGame.replT (damageWithPreventionEffects source damage extra)).run g =
      (ReplGame.replT (preventionAftermath extra paid)).run
        (markPreventionAttempts false ((ReplGame.replacePrimitive source damage).run prepared)) := by
  dsimp only
  simp only [damageWithPreventionEffects, preventionAttemptScope, ReplGame.lookL, ReplGame.replT,
    replaceLookN, EffI.run]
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

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let shield := [-1, 0, 1, 0, -1, -1, 0, 0, 0, -1, 1]
  let redirect := [-1, 0, 1, 0, -1, -1, 3, 1, 1, -1, 0]
  let cannotPrevent := [-1, 0, 10, -1, -1, -1, 10, 0, 0, -1, 0]
  let initial (first : Nat) : Game :=
    { objs := [], pls := [player, player], fresh := 1, picks := fun _ => first
      ext := fun tag => if tag = ReplGame.rTag then [shield, redirect, cannotPrevent] else [] }
  let e := damageWithPreventionEffects 7 (.dmgPl 0 3 false) fun row prevented =>
    if row == 0 then .prims 7 [.life 0 (1 + (prevented : Int))] else .prims 7 []
  let firstShield := (ReplGame.replT e).run (initial 0)
  let firstRedirect := (ReplGame.replT e).run (initial 1)
  firstShield.pls.map (·.life) == [21, 17] && firstRedirect.pls.map (·.life) == [20, 17] &&
    firstShield.ext ReplGame.rTag == [shield, redirect, cannotPrevent] &&
    firstRedirect.ext ReplGame.rTag == [shield, redirect, cannotPrevent] &&
    (firstShield.ext ReplGame.preventionAttemptTag).isEmpty

end CR.PrevExtra

import CR.GameValidStackP7

/-! # 603.7f: delayed triggers created by a draw replacement -/

namespace CR.DrawReplacementDelay
open CR.Gm CR.GameValid CR.GameValidStack

/-- A configured draw replacement can create a delayed trigger. Capture the
replacement source's controller before running the replacement. -/
def withDelayedDraw (X : RCtx) (source ability : Nat) (opts : DOpt)
    (pattern : Event → Bool) (applies : Game → Nat → Bool) : RCtx :=
  { X with drawR := fun g player => (X.drawR g player).map fun effect =>
    if applies g player then
      match findBf g source with
      | some card => .seq effect (.delay source (ctlLive g card) ability opts pattern)
      | none => effect
    else effect }

theorem draw_replacement_delay_controller (X : RCtx) (g : Game) (source ability player : Nat)
    (card : GO) (effect : EffI) (opts : DOpt) (pattern : Event → Bool) (applies : Game → Nat → Bool)
    (chosen : X.drawR g player = some effect) (matched : applies g player = true)
    (sourceFound : findBf g source = some card) :
    let after := effect.run g
    (drawC (withDelayedDraw X source ability opts pattern applies) player g).dnew =
      after.dnew ++ [{ ctrl := ctlLive g card, src := source, k := ability, dur := opts.dur, ref := opts.ref, born := after.evs.length, pat := pattern, tag := after.cleanups }] := by
  simp [drawC, withDelayedDraw, chosen, matched, sourceFound, EffI.run]

theorem unreplaced_draw_has_no_delay (X : RCtx) (g : Game) (source ability player : Nat)
    (opts : DOpt) (pattern : Event → Bool) (applies : Game → Nat → Bool)
    (ordinary : X.drawR g player = none) :
    drawC (withDelayedDraw X source ability opts pattern applies) player g = drawG player g := by
  simp [drawC, withDelayedDraw, ordinary]

end CR.DrawReplacementDelay

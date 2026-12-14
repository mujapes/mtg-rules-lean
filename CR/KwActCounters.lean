import CR.GameValidP3
import CR.ActEv
/-!
# 701.41 support, 701.68 blight: keyword actions that put counters, on the loop's effects (R23)

Both are `EffI.prims` with the loop's counter primitives (`Prim.plus`, `Prim.minus`, 122.1):
* 701.41a support N: a plus-one counter on each of up to N (other) target creatures: `supportE`
  (target legality and "other" are the targeting rules, 115/601.2c, card data `R.ntg`)
* 701.68a blight N: N minus-one counters on a creature the player controls: `blightE`
* 701.68b a player can't choose to blight if they can't put the counters (no creature): `blightOK`
* 701.68c "the blighted creature" is the chosen permanent: the effect's argument
Theorems: exactly the counters and one counter event; nothing for a creature gone (608.2b).
-/
namespace CR.KwActCounters
open CR CR.Gm CR.GameValid

/-- 701.41a: support on the listed targets -/
def supportE (src : Nat) (ts : List Nat) : GameValid.EffI := .prims src (ts.map fun t => .plus t 1)

/-- 701.68a: player pl blights N on creature t; W3 (701.68d): then the blight event [17, pl, n] (ActEv) -/
def blightE (pl src t n : Nat) : GameValid.EffI := .seq (.prims src [.minus t n]) (ActEv.actEv 17 pl n)

/-- 701.68b: pl can choose to blight N only if they control a creature on the battlefield -/
def blightOK (g : Game) (pl n : Nat) : Bool :=
  n == 0 || g.objs.any (fun o => onBf o && o.p.ctrl == pl && o.p.isCreature)

/-- 701.68b: no creature, no blight -/
theorem blight_needs_creature (g : Game) (pl n : Nat) (hn : n ≠ 0)
    (h : ∀ o ∈ g.objs, onBf o = true → o.p.ctrl = pl → o.p.isCreature = false) : blightOK g pl n = false := by
  have e : g.objs.any (fun o => onBf o && o.p.ctrl == pl && o.p.isCreature) = false := by
    rw [List.any_eq_false]; intro o ho hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [h o ho hx.1.1 hx.1.2] at hx; exact Bool.false_ne_true hx.2
  simp [blightOK, e, hn]

/-- 701.41a one counter: a present permanent gets one plus-one counter and one counter event -/
theorem plus_one (src : Nat) (g : Game) (t : Nat) (h : present g t = true) :
    prim src g (.plus t 1) = stampSpecialCounter
      { onObj g t (fun o => { o with p := { o.p with plus := o.p.plus + 1 } }) with
        evs := g.evs ++ [.ctr t 1, specialCounterPlacement g t .plus 1] } t .plus := by
  simp [prim, h]

/-- 608.2b: a target that is gone gets nothing -/
theorem plus_gone (src : Nat) (g : Game) (t n : Nat) (h : present g t = false) : prim src g (.plus t n) = g := by
  simp [prim, h]

/-- 701.68a: blight N on a present creature: N minus-one counters, one counter event of -N -/
theorem blight_run (src : Nat) (g : Game) (t n : Nat) (h : present g t = true) (hn : n ≠ 0) :
    prim src g (.minus t n) = stampSpecialCounter
      { onObj g t (fun o => { o with p := { o.p with minus := o.p.minus + n } }) with
        evs := g.evs ++ [.ctr t (-(n : Int)), specialCounterPlacement g t .minus n] } t .minus := by
  simp [prim, h, hn]

/-- blight 0 does nothing -/
theorem blight_zero (src : Nat) (g : Game) (t : Nat) : prim src g (.minus t 0) = g := by simp [prim]

/-- the counters land on the chosen permanent only (701.68c: "the blighted creature") -/
theorem blight_only_target (src : Nat) (g : Game) (t n : Nat) (o : GO) (ho : o ∈ g.objs) (hne : o.p.id ≠ t) :
    o ∈ (prim src g (.minus t n)).objs := by
  simp only [prim]; split
  · exact ho
  · simp only [stampSpecialCounter_objs, onObj, List.mem_map]
    exact ⟨o, ho, by simp [hne]⟩

/-- support: the effect is one plus-one primitive per target, in order -/
theorem support_prims (src : Nat) (ts : List Nat) : supportE src ts = .prims src (ts.map fun t => .plus t 1) := rfl

theorem support_length (src : Nat) (ts : List Nat) : (ts.map fun t => Prim.plus t 1).length = ts.length := by simp

end CR.KwActCounters

import CR.GameCast
/-!
# 601.2i "becomes cast" event, and cast triggers (603.2; 702.108 prowess as the example family)

A spell becomes cast when the last step of 601.2 finishes; "whenever you cast" abilities
trigger then. castE = GameCast.cast plus that event when the cast happened.
-/
namespace CR.Gm
open CR

def castE (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) : CS :=
  let c' := cast cost sorc m c pl i
  if c'.ps.s.stack.length = c.ps.s.stack.length then c' else
  match findHand c.ps.s.g pl i with
  | none => c'
  | some o => { c' with ps := { c'.ps with s := { c'.ps.s with g :=
      { c'.ps.s.g with evs := c'.ps.s.g.evs ++ [.cast c.ps.s.g.fresh o.p.name pl] } } } }

/-- "whenever you cast a [quality] spell": the event's caster is this object's controller
and the card satisfies `q` (e.g. noncreature for prowess 702.108a). -/
def youCast (q : Nat → Bool) : GPat := fun o e =>
  match e with
  | .cast _ n c => c == o.p.ctrl && q n
  | _ => false

/-- 702.108a prowess = youCast (not a creature card) on the creature itself. -/
def prowess (isCreature : Nat → Bool) : GPat := youCast fun n => !isCreature n

theorem prowess_fires (isC : Nat → Bool) (o : GO) (s n : Nat) (h : isC n = false) :
    prowess isC o (.cast s n o.p.ctrl) = true := by simp [prowess, youCast, h]

theorem prowess_creature_quiet (isC : Nat → Bool) (o : GO) (s n c : Nat) (h : isC n = true) :
    prowess isC o (.cast s n c) = false := by simp [prowess, youCast, h]

theorem youCast_opponent_quiet (q : Nat → Bool) (o : GO) (s n c : Nat) (h : c ≠ o.p.ctrl) :
    youCast q o (.cast s n c) = false := by simp [youCast, h]

/-- a cast that did not happen emits no cast event (casting unchanged). -/
theorem castE_none (cost sorc m) (c : CS) (pl i : Nat)
    (h : (cast cost sorc m c pl i).ps.s.stack.length = c.ps.s.stack.length) :
    castE cost sorc m c pl i = cast cost sorc m c pl i := by simp [castE, h]

end CR.Gm

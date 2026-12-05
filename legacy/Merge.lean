/-! Merged permanents and transform (731.2i vs 712.7/701.27d, HOLES #240).
712.7: only a permanent represented by a double-faced card can transform; otherwise
nothing happens. 731.2i: a merged permanent "is not a double-faced permanent", yet
transforming it turns each double-faced component.
Proved: for a merged permanent with at least one DFC component, the literal 712.7
reading (nothing happens) and 731.2i give different results; perfected rule
"a merged permanent can transform iff some component can" agrees with 731.2i and,
on single-card permanents, with 712.7. -/

structure Comp where
  dfc : Bool
  back : Bool    -- showing back face
deriving DecidableEq

def turn (c : Comp) : Comp := if c.dfc then { c with back := !c.back } else c

/-- 712.7 literal: a merged permanent (≥2 components) is not a DFC -> unchanged -/
def tr712 (cs : List Comp) : List Comp :=
  match cs with
  | [c] => [turn c]
  | _ => cs

/-- 731.2i -/
def tr731 (cs : List Comp) : List Comp := cs.map turn

theorem disagree (c d : Comp) (h : c.dfc = true) : tr712 [c, d] ≠ tr731 [c, d] := by
  intro e
  simp [tr712, tr731, turn, h] at e
  cases c; simp_all

theorem single_agree (c : Comp) : tr712 [c] = tr731 [c] := rfl

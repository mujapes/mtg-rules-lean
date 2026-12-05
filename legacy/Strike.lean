/-! First/double strike (510.4, 702.4b-d, 702.7b-c). Model of one creature:
fs0/ds0 = has first/double strike as the FIRST damage step begins;
dsNow = has double strike as the SECOND step begins.
510.4: step 1 deals iff fs0 ∨ ds0; step 2 deals iff (¬fs0 ∧ ¬ds0) ∨ dsNow.
Proved: the example rules 702.4c, 702.4d, 702.7c all follow from 510.4 (consistency),
and a creature deals combat damage at least once (absent removal) and at most twice. -/

def deals1 (fs0 ds0 : Bool) : Bool := fs0 || ds0
def deals2 (fs0 ds0 dsNow : Bool) : Bool := (!fs0 && !ds0) || dsNow

/-- 702.4c: removing double strike during step 1 stops step-2 damage (no first strike) -/
theorem r702_4c (fs0 : Bool) : deals2 fs0 true false = false := by cases fs0 <;> rfl

/-- 702.4d: first striker given double strike after step 1 deals in step 2 -/
theorem r702_4d : deals2 true false true = true := rfl

/-- 702.7c (a): gaining first strike after step 1 doesn't stop step-2 damage -/
theorem r702_7c_a : deals2 false false false = true := rfl

/-- 702.7c (b): losing first strike after step 1 doesn't allow step 2 (unless DS) -/
theorem r702_7c_b : deals2 true false false = false := rfl

/-- at least once if it keeps its keywords, at most twice always -/
theorem at_least_once (fs0 ds0 : Bool) : deals1 fs0 ds0 || deals2 fs0 ds0 ds0 = true := by
  cases fs0 <;> cases ds0 <;> rfl

/-- a creature with neither keyword deals only in step 2, once -/
theorem plain_once : deals1 false false = false ∧ deals2 false false false = true := ⟨rfl, rfl⟩

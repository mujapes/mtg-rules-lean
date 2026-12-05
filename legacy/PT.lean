/-! Power/toughness (HOLES #43). 302.4: "Power and toughness are characteristics only
creatures have." 208.3: a noncreature object not on the battlefield with printed P/T
has it (e.g. a Vehicle card in a graveyard).
Proved: (1) the two rules together are inconsistent on any such object;
(2) perfected 302.4 ("on the battlefield, only creatures have P/T; elsewhere an
object has P/T iff printed") is consistent and agrees with 302.4 on the battlefield. -/

structure Obj where
  creature : Bool
  onBf : Bool
  printedPT : Bool

/-- 302.4 as a constraint on a "has P/T" predicate -/
def r302 (hasPT : Obj → Bool) : Prop := ∀ o, hasPT o = true → o.creature = true
/-- 208.3 -/
def r208 (hasPT : Obj → Bool) : Prop :=
  ∀ o, o.creature = false → o.onBf = false → o.printedPT = true → hasPT o = true

theorem inconsistent (hasPT : Obj → Bool) (h1 : r302 hasPT) (h2 : r208 hasPT) : False := by
  have := h1 ⟨false, false, true⟩ (h2 ⟨false, false, true⟩ rfl rfl rfl)
  simp at this

def ptP (o : Obj) : Bool := if o.onBf then o.creature else (o.creature || o.printedPT)

theorem p_sat208 : r208 ptP := by
  intro o hc hb hp; simp [ptP, hb, hp]

theorem p_agrees_bf (o : Obj) (h : o.onBf = true) (hpt : ptP o = true) : o.creature = true := by
  simpa [ptP, h] using hpt

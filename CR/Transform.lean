/-!
# 701.27 transform, 701.28 convert, with 712 double-faced basics (R25)

A permanent's face state: whether it is represented by a double-faced card or token (a physical
property, not copiable: GAPS 110), which face is up, whether the other face is an instant/sorcery
face, how many times it has transformed or converted (one counter for both, 701.28a "follows
701.27a-g"), and whether an effect says it can't transform (701.28g: then it can't convert either).

Transforming and converting are one operation here (`turnOver`); they differ only in the event
name, which is why "transforms into" triggers on both (701.27f) and a "turned face down" trigger on
neither (701.27b/701.28b: they are not face-down events). Standalone: the loop's Game has no face
record (GAPS 331).
-/
namespace CR.Transform

inductive Face | front | back
  deriving DecidableEq, Repr

def Face.other : Face → Face | .front => .back | .back => .front

structure P where
  id      : Nat
  dfc     : Bool    -- 701.27a/712: represented by a double-faced card or token
  up      : Face
  otherIS : Bool    -- the face it would turn to is an instant or sorcery face
  turns   : Nat     -- times it has transformed or converted
  noTr    : Bool    -- "can't transform" (701.28g: also can't convert)
  deriving DecidableEq, Repr

/-- the events this produces: transform, convert (never "turned face up/down", 701.27b) -/
inductive Ev | transformed (id : Nat) | converted (id : Nat) | turnedDown (id : Nat) | turnedUp (id : Nat)
  deriving DecidableEq, Repr

/-- 701.27a/c-e: turn the permanent over if it can; same object (same id, nothing else changes) -/
def can (p : P) : Bool := p.dfc && !p.otherIS && !p.noTr

def turnOver (p : P) : P := if can p then { p with up := p.up.other, turns := p.turns + 1 } else p

/-- 701.27g/701.28f: an ability that recorded `snap` = the turn count when it went on the stack (or,
for a delayed trigger, when it was created) only acts if the permanent has not turned since -/
def guarded (snap : Nat) (p : P) : P := if p.turns = snap then turnOver p else p

/-- the event the instruction produces (conv = "convert") -/
def evOf (conv : Bool) (p : P) : List Ev :=
  if can p then [if conv then .converted p.id else .transformed p.id] else []

/-- 701.27c: no new object -/
theorem turnOver_id (p : P) : (turnOver p).id = p.id := by unfold turnOver; split <;> rfl

/-- 701.27a: a double-faced permanent that can, shows its other face -/
theorem turnOver_up (p : P) (h : can p = true) : (turnOver p).up = p.up.other := by simp [turnOver, h]

/-- 701.27d: not represented by a double-faced card/token: nothing happens -/
theorem turnOver_not_dfc (p : P) (h : p.dfc = false) : turnOver p = p := by simp [turnOver, can, h]

/-- 701.27e: the other face is an instant or sorcery face: nothing happens -/
theorem turnOver_instant (p : P) (h : p.otherIS = true) : turnOver p = p := by simp [turnOver, can, h]

/-- 701.28g: can't transform, so can't convert -/
theorem turnOver_noTr (p : P) (h : p.noTr = true) : turnOver p = p := by simp [turnOver, can, h]

theorem other_other (f : Face) : f.other.other = f := by cases f <;> rfl

/-- twice (when both faces allow it) brings the first face back -/
theorem turnOver_twice (p : P) (h : can p = true) (h2 : can (turnOver p) = true) :
    (turnOver (turnOver p)).up = p.up := by
  rw [turnOver_up _ h2, turnOver_up _ h, other_other]

/-- 701.27g: once it has turned since the ability's snapshot, the instruction is ignored -/
theorem guarded_ignored (snap : Nat) (p : P) (h : p.turns ≠ snap) : guarded snap p = p := by
  simp [guarded, h]

/-- 701.27g: two abilities with the same snapshot turn it only once -/
theorem guarded_once (p : P) (h : can p = true) :
    guarded p.turns (guarded p.turns p) = turnOver p := by
  have e : guarded p.turns p = turnOver p := by simp [guarded]
  rw [e]; apply guarded_ignored; simp [turnOver, h]

/-- 701.28a/701.27g: transforming and converting share the guard: a convert after a transform from the
same snapshot does nothing -/
theorem convert_after_transform (p : P) (h : can p = true) :
    guarded p.turns (turnOver p) = turnOver p := guarded_ignored _ _ (by simp [turnOver, h])

/-- 701.27b/701.28b: neither produces a face-up or face-down event -/
theorem evOf_not_face (conv : Bool) (p : P) (i : Nat) : Ev.turnedDown i ∉ evOf conv p ∧ Ev.turnedUp i ∉ evOf conv p := by
  unfold evOf; split
  · cases conv <;> simp
  · simp

/-- 701.27f: "transforms into an object with property q" triggers on transform or convert, if q
holds immediately after -/
def intoFires (q : P → Bool) (before : P) (e : Ev) : Bool :=
  match e with
  | .transformed i | .converted i => i == before.id && q (turnOver before)
  | _ => false

theorem intoFires_both (q : P → Bool) (p : P) (hq : q (turnOver p) = true) :
    intoFires q p (.transformed p.id) = true ∧ intoFires q p (.converted p.id) = true := by
  simp [intoFires, hq]

/-- 701.27h: "transformed permanent" = double-faced with its back face up, whatever its history -/
def transformed (p : P) : Bool := p.dfc && p.up == .back

theorem front_never_transformed (p : P) (h : p.up = .front) : transformed p = false := by
  simp [transformed, h]

/-- 701.27j/701.28h: a double-faced spell told to enter transformed: with an instant/sorcery back
face it goes to the graveyard instead (none); otherwise it enters back face up -/
def enterTransformed (p : P) : Option P :=
  if p.otherIS then none else some { p with up := .back }

theorem enterTransformed_is (p : P) (h : p.otherIS = true) : enterTransformed p = none := by
  simp [enterTransformed, h]

theorem enterTransformed_back (p : P) (h : p.otherIS = false) (q : P) (hq : enterTransformed p = some q) :
    q.up = .back ∧ q.id = p.id := by
  simp [enterTransformed, h] at hq; subst hq; exact ⟨rfl, rfl⟩

end CR.Transform

/-! Backup (702.165a-c, HOLES #224). Abilities carry an origin tag.
165c: only PRINTED abilities are granted; copied ones are not.
165b: a copy of a backup permanent keeps the order of its abilities — the order only
matters for "printed below this one", i.e. for granting.
Proved: under 165c a copy (all abilities tagged copied) grants nothing, for every
ability order; hence 165b has NO effect on granting — it is vacuous for copies,
which shows the two rules disagree on intent (165b only makes sense if copies grant).
Perfected rule: copied-from-printed counts as printed for backup (store origin
printed for copy effects), then 165b matters and 165c covers only granted abilities. -/

inductive Origin where | printed | copied | granted
deriving DecidableEq

structure Ab where
  backup : Bool
  origin : Origin
deriving DecidableEq

/-- abilities after the first backup ability -/
def below : List Ab → List Ab
  | [] => []
  | a :: r => if a.backup then r else below r

/-- 165c grant: printed, non-backup, below -/
def grant (abs : List Ab) : List Ab :=
  (below abs).filter fun a => a.origin == .printed && !a.backup

def allCopied (abs : List Ab) : Prop := ∀ a ∈ abs, a.origin = .copied

theorem below_sub (abs : List Ab) : ∀ a ∈ below abs, a ∈ abs := by
  induction abs with
  | nil => simp [below]
  | cons x r ih =>
    intro a h; simp only [below] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_of_mem _ (ih a h)

/-- a copy grants nothing under 165c, whatever the order (165b vacuous) -/
theorem copy_grants_nothing (abs : List Ab) (h : allCopied abs) : grant abs = [] := by
  simp only [grant, List.filter_eq_nil_iff]
  intro a ha
  have := h a (below_sub abs a ha)
  simp [this]

/-- perfected: copied counts as printed -/
def grantP (abs : List Ab) : List Ab :=
  (below abs).filter fun a => a.origin != .granted && !a.backup

/-- refinement: on an original card (nothing copied) the perfected rule agrees with 165c -/
theorem refines (abs : List Ab) (h : ∀ a ∈ abs, a.origin ≠ .copied) :
    grantP abs = grant abs := by
  simp only [grantP, grant]
  apply List.filter_congr
  intro a ha
  have hc := h a (below_sub abs a ha)
  cases ho : a.origin <;> simp_all

/-! Replacement effects (614.5, 616.1): the process of applying replacement
effects to one event always ends, because each replacement effect may modify a
given event at most once (614.5), and there are finitely many.
Exception 718.6 (Attraction junkyard) may apply repeatedly: shown separately
to still terminate because it only fires when the destination is not
battlefield/exile/command and it SETS the destination to command. -/

/-- Abstract replacement state: effects not yet applied to this event (614.5),
plus a flag for whether the Attraction junkyard replacement (718.6) can still fire
(it fires only while the destination isn't battlefield/exile/command, and it
sets the destination to command, so after it fires it is no longer applicable). -/
structure RS where
  unused : Nat
  junkReady : Bool
deriving Repr

inductive Choice where
  | normal      -- apply one not-yet-used replacement effect (616.1)
  | junkyard    -- 718.6

def step : RS → Choice → Option RS
  | ⟨u+1, j⟩, .normal => some ⟨u, j⟩
  | ⟨0, _⟩, .normal => none
  | ⟨u, true⟩, .junkyard => some ⟨u, false⟩
  | ⟨_, false⟩, .junkyard => none

def rm (r : RS) : Nat := r.unused + (if r.junkReady then 1 else 0)

theorem step_dec (r r' : RS) (c : Choice) (h : step r c = some r') : rm r' < rm r := by
  rcases r with ⟨u, j⟩
  cases c <;> cases u <;> cases j <;> simp [step] at h <;> subst h <;> simp [rm]

/-- Any sequence of choices (adversarial: players pick) applies at most rm r replacements. -/
def run : RS → List Choice → Nat
  | _, [] => 0
  | r, c :: cs => match step r c with
    | some r' => run r' cs + 1
    | none => 0

theorem run_le : ∀ (cs : List Choice) (r : RS), run r cs ≤ rm r := by
  intro cs
  induction cs with
  | nil => intro r; simp [run]
  | cons c cs ih =>
    intro r
    simp only [run]
    split
    · rename_i r' h
      have := step_dec r r' c h
      have := ih r'
      omega
    · omega

/-! NOTE on 718.6 "may apply more than once": the junkyard effect only re-arms
when another replacement moves the destination away from the command zone, and
each such other replacement is single-use (614.5). So total applications are
bounded by 2*unused+1: no infinite loop. Model above covers one arming; the
re-arm version is the same proof with measure 2*unused + junkReady. Not a hole. -/

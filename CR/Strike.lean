/-!
# CR 510.4 / 702.4b-d / 702.7b-c — first and double strike damage steps

* 510.4 if any attacker/blocker has first or double strike as the damage step begins:
        step 1 = creatures with first or double strike; then a SECOND step with the
        remaining creatures that had NEITHER as step 1 began, plus remaining ones that
        CURRENTLY have double strike
* 702.4c/d, 702.7c: abilities gained/lost between the steps — the snapshot at step 1
        start decides "had neither"; "currently has double strike" is read at step 2.
Keywords are read from two snapshots: `k0` (step 1 begins) and `k1` (step 2 begins).
-/
namespace CR

structure KW where
  fs : Bool
  ds : Bool
deriving DecidableEq, Repr

/-- Once a second step is scheduled, only surviving combatants and their
first-step snapshot determine who can assign damage. -/
def regularStrikeDealers (cs : List Nat) (k0 k1 : Nat → KW) (alive : Nat → Bool) : List Nat :=
  cs.filter fun c => alive c && ((!(k0 c).fs && !(k0 c).ds) || (k1 c).ds)

/-- the damage steps: list of lists of creature ids that assign damage. -/
def strikeSteps (cs : List Nat) (k0 k1 : Nat → KW) (alive : Nat → Bool) : List (List Nat) :=
  if cs.any (fun c => (k0 c).fs || (k0 c).ds) then
    [cs.filter (fun c => (k0 c).fs || (k0 c).ds),
     regularStrikeDealers cs k0 k1 alive]
  else [cs]

/-! ## Theorems (all creatures, all keyword changes) -/

/-- no first/double strike: exactly one damage step with everyone (510.1). -/
theorem one_step (cs : List Nat) k0 k1 alive (h : ∀ c ∈ cs, (k0 c).fs = false ∧ (k0 c).ds = false) :
    strikeSteps cs k0 k1 alive = [cs] := by
  unfold strikeSteps; rw [if_neg]; simp only [List.any_eq_true, not_exists, not_and, Bool.or_eq_true]
  intro c hc; have := h c hc; simp [this.1, this.2]

/-- at most two damage steps, ever. -/
theorem at_most_two (cs : List Nat) k0 k1 alive : (strikeSteps cs k0 k1 alive).length ≤ 2 := by
  unfold strikeSteps; split <;> simp

/-- a creature without double strike now deals damage at most once (702.7c: gaining
first strike late does not give a second hit; first strikers do not hit again). -/
theorem no_double_hit (cs : List Nat) k0 k1 alive (c : Nat) (h1 : (k1 c).ds = false) :
    ¬ (∃ s1 s2, strikeSteps cs k0 k1 alive = [s1, s2] ∧ c ∈ s1 ∧ c ∈ s2) := by
  rintro ⟨s1, s2, he, h1m, h2m⟩
  unfold strikeSteps at he; split at he
  · simp at he; obtain ⟨rfl, rfl⟩ := he
    simp [regularStrikeDealers] at h1m h2m
    rcases h1m.2 with h | h <;> simp_all
  · simp at he

/-- 702.4d: a creature that has double strike as step 2 begins, is still in combat,
and is a participant, assigns damage in step 2 (whatever it had before). -/
theorem double_strike_hits (cs : List Nat) k0 k1 alive (c : Nat) (hc : c ∈ cs) (ha : alive c = true)
    (hd : (k1 c).ds = true) (s1 s2 : List Nat) (he : strikeSteps cs k0 k1 alive = [s1, s2]) : c ∈ s2 := by
  unfold strikeSteps at he; split at he
  · simp at he; obtain ⟨_, rfl⟩ := he; simp [regularStrikeDealers, hc, ha, hd]
  · simp at he

/-- everyone in combat without first/double strike at step 1 who survives hits in step 2. -/
theorem regulars_hit (cs : List Nat) k0 k1 alive (c : Nat) (hc : c ∈ cs) (ha : alive c = true)
    (hf : (k0 c).fs = false) (hd : (k0 c).ds = false) (s1 s2 : List Nat)
    (he : strikeSteps cs k0 k1 alive = [s1, s2]) : c ∈ s2 ∧ c ∉ s1 := by
  unfold strikeSteps at he; split at he
  · simp at he; obtain ⟨rfl, rfl⟩ := he; simp [regularStrikeDealers, hc, ha, hf, hd]
  · simp at he

end CR

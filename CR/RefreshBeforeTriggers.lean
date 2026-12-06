/-!
# GAPS 220/228: "continuous effects are reapplied before trigger check" as ONE general rule
Engine rule: after ANY event, characteristics are recomputed (layers) and THEN trigger conditions
are matched. The per-keyword sentences (702.131d city's blessing, 702.195c) become instances: their
extra reapply is redundant because recomputation is idempotent.
-/
namespace CR.RBT

variable {S T : Type}

/-- general step: apply event, refresh, match triggers on the refreshed state -/
def stepT (refresh : S → S) (matchT : S → List T) (ev : S → S) (s : S) : S × List T :=
  let s' := refresh (ev s); (s', matchT s')

/-- the keyword patch: an extra refresh right after the designation is gained -/
def stepPatched (refresh : S → S) (matchT : S → List T) (ev : S → S) (s : S) : S × List T :=
  stepT refresh matchT (fun x => refresh (ev x)) s

/-- with idempotent refresh, the per-keyword patch adds nothing: the general rule already covers it -/
theorem patch_redundant (refresh : S → S) (matchT : S → List T) (ev : S → S) (s : S)
    (hid : ∀ x, refresh (refresh x) = refresh x) :
    stepPatched refresh matchT ev s = stepT refresh matchT ev s := by
  simp [stepPatched, stepT, hid]

/-- triggers never see un-refreshed characteristics -/
theorem sees_refreshed (refresh : S → S) (matchT : S → List T) (ev : S → S) (s : S) :
    (stepT refresh matchT ev s).2 = matchT (refresh (ev s)) := rfl
end CR.RBT

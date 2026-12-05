/-!
# 603.4 intervening "if" clause, as ONE rule for every trigger
"When/Whenever/At [event], if [condition], [effect]": the ability triggers only if the
condition is true when the event happens, and on resolution it does nothing unless the
condition is still true. State type σ is generic; `cond` is any state predicate.
-/
namespace CR.IIf

variable {σ : Type}

def triggers (cond : σ → Bool) (atEvent : σ) : Bool := cond atEvent

/-- resolution: apply the effect only if the condition holds now -/
def resolve (cond : σ → Bool) (eff : σ → σ) (now : σ) : σ := if cond now then eff now else now

theorem false_at_event_never (cond : σ → Bool) (s : σ) (h : cond s = false) : triggers cond s = false := h

theorem false_at_res_nothing (cond : σ → Bool) (eff : σ → σ) (s : σ) (h : cond s = false) : resolve cond eff s = s := by
  simp [resolve, h]

/-- if the effect falsifies the condition, a second copy of the trigger does nothing
(evolve, 'if you have no cards in hand', threshold-style once-only patterns) -/
theorem self_limiting (cond : σ → Bool) (eff : σ → σ) (s : σ) (hk : ∀ x, cond (eff x) = false) :
    resolve cond eff (resolve cond eff s) = resolve cond eff s := by
  unfold resolve; by_cases h : cond s <;> simp [h, hk]

/-- a condition that no effect in between can change: resolving = applying when it triggered -/
theorem stable (cond : σ → Bool) (eff : σ → σ) (s : σ) (h : cond s = true) : resolve cond eff s = eff s := by
  simp [resolve, h]
end CR.IIf

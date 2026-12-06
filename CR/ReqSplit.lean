/-!
# GAP 7 (509.1c/508.1d requirement maximisation blow-up): the independent case is per-creature
When no restriction links creatures (no "can't block alone", no blocker/attacker caps, no
cost to attack/block), legal declarations are a PRODUCT of per-creature options and the number of
requirements obeyed is a SUM of per-creature counts. Then choosing each creature's best option
independently is globally maximal: linear in creatures instead of exponential.
Linked restrictions fall back to the full search (BlockReq.maximal_exists).
-/
namespace CR.ReqSplit

/-- total obeyed for a declaration = one option per creature -/
def total {O} (score : Nat → O → Nat) : List O → Nat → Nat
  | [], _ => 0
  | o :: os, i => score i o + total score os (i+1)

/-- each creature's choice beats any alternative => the whole declaration beats any alternative -/
theorem pointwise_max {O} (score : Nat → O → Nat) :
    ∀ (best other : List O) (i : Nat), best.length = other.length →
      (∀ k (h1 : k < best.length) (h2 : k < other.length), score (i+k) other[k] ≤ score (i+k) best[k]) →
      total score other i ≤ total score best i := by
  intro best; induction best with
  | nil => intro other i hl _; cases other <;> simp_all [total]
  | cons b bs ih =>
    intro other i hl h
    cases other with
    | nil => simp at hl
    | cons o os =>
      simp only [total]
      have h0 := h 0 (by simp) (by simp)
      have hr := ih os (i+1) (by simpa using hl) (fun k h1 h2 => by
        have := h (k+1) (by simpa using h1) (by simpa using h2)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
      simp at h0; omega
end CR.ReqSplit

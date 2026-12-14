import CR.GameReplace
import CR.GameWin
/-!
# Termination of the real loop's inner fixpoints (PLAN goal 2)

The two automatic loops inside one game action are:
* the 117.5 window (`window (wsys abil)`): SBA rounds on the layered board (613 `setPT`, then
  704.3), each round collecting triggers; defined by well-founded recursion on `μ` (no fuel);
* the 616.1 replacement loop (`replaceF`, used by `runPrimsR` and every replaced event): fuel =
  number of replacement effects.

Proved here, for all states, all cards, all layer functions and all replacement effects:
* `sbaFuel_eq`     : a fuel-bounded SBA loop with fuel ≥ μ gives exactly the fixpoint `sbaFix`
                     (the cutoff is never what stops it)
* `windowF_eq`     : the same for the real window `wsys`, incl. the layered P/T recomputation:
                     fuel ≥ μ g (a measure of the game) suffices and equals `window`
* `sbaFuel_settled`: with that fuel the result has no applicable SBA
* `replaceF_fuel`  : 616.1 + 614.5: any fuel ≥ the number of replacement effects gives the same
                     result, so `replace`'s fuel cutoff is never hit; `replace_fuel_free`
                     states it for `replace` itself

Infinite mandatory loops (733.4, HOLES #241/#242) cannot occur inside these: each SBA round
lowers μ and each replacement effect applies at most once per event (614.5). A mandatory loop
can only arise ACROSS inputs (trigger -> stack -> resolve -> trigger), i.e. in the input
sequence driven by priority passes, which the whole-game theorems quantify over.
-/
namespace CR
open CR.Gm

variable {σ : Type}

/-- the SBA loop with an explicit fuel cutoff -/
def sbaFuel (W : SBASys σ) : Nat → σ → σ
  | 0, s => s
  | k + 1, s => if W.applies s = true then sbaFuel W k (W.sba s) else s

theorem sbaFix_eq (W : SBASys σ) (s : σ) :
    sbaFix W s = if W.applies s = true then sbaFix W (W.sba s) else s := by
  rw [sbaFix]; split <;> simp_all

/-- THEOREM: fuel ≥ μ suffices; the fuel-bounded loop equals the fixpoint -/
theorem sbaFuel_eq (W : SBASys σ) : ∀ (k : Nat) (s : σ), W.μ s ≤ k → sbaFuel W k s = sbaFix W s
  | 0, s, hk => by
    cases ha : W.applies s with
    | false => simp [sbaFuel, sbaFix_idle W s ha]
    | true => have := W.dec s ha; omega
  | k + 1, s, hk => by
    rw [sbaFix_eq]
    simp only [sbaFuel]
    split
    · rename_i ha; have := W.dec s ha; exact sbaFuel_eq W k _ (by omega)
    · rfl

/-- THEOREM: with fuel ≥ μ the loop ends with no SBA applicable (it is the fixpoint) -/
theorem sbaFuel_settled (W : SBASys σ) (k : Nat) (s : σ) (hk : W.μ s ≤ k) :
    W.applies (sbaFuel W k s) = false := by
  rw [sbaFuel_eq W k s hk]
  exact sbaFix_done W s

/-- the real 117.5 window with a fuel cutoff on its SBA rounds -/
def windowF {τ : Type} (W : WinSys σ τ) (k n active : Nat) (s : σ) : σ :=
  let s1 := sbaFuel W.toSBASys k s
  W.withStack s1 (putWaiting (W.orderKey s1 n active) (W.pend s1) (W.stackOf s1))

/-- THEOREM (real game): for the real window — layered P/T recomputation (613) then SBAs
(704.3) each round, triggers collected — any fuel ≥ μ g gives exactly `window` -/
theorem windowF_eq (abil : GO → List GPat) (k n active : Nat) (s : WG) (hk : μ s.g ≤ k) :
    windowF (wsys abil) k n active s = window (wsys abil) n active s := by
  unfold windowF window
  rw [sbaFuel_eq (wsys abil).toSBASys k s hk]

/-! ## 616.1 replacement loop -/

variable {ε : Type}

theorem cands_nil (e : ε) : cands ([] : List (Rep ε)) e = [] := by simp [cands]

theorem filter_tag_lt (rs : List (Rep ε)) (r : Rep ε) (hr : r ∈ rs) :
    (rs.filter (·.tag != r.tag)).length < rs.length := by
  induction rs with
  | nil => cases hr
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hr with rfl | hx
    · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · split
      · simp only [List.length_cons]; exact Nat.succ_lt_succ (ih hx)
      · simp only [List.length_cons]; exact Nat.lt_succ_of_lt (ih hx)

/-- THEOREM (616.1 + 614.5): every fuel ≥ the number of replacement effects gives the same
result — the loop always stops because effects run out, never because fuel does -/
theorem replaceF_fuel (pick : List (Rep ε) → ε → Nat) :
    ∀ (n m : Nat) (rs : List (Rep ε)) (e : ε), rs.length ≤ n → rs.length ≤ m →
      replaceF pick n rs e = replaceF pick m rs e
  | 0, m, rs, e, hn, _ => by
    have : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases m <;> simp [replaceF, cands_nil]
  | n + 1, 0, rs, e, _, hm => by
    have : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [replaceF, cands_nil]
  | n + 1, m + 1, rs, e, hn, hm => by
    simp only [replaceF]
    split
    · rfl
    · rename_i c cs hc
      have hr : (c :: cs).getD (pick (c :: cs) e) c ∈ rs :=
        cands_sub rs e _ (by rw [hc]; exact getD_mem _ _ _ (List.mem_cons_self ..))
      have hl := filter_tag_lt rs _ hr
      split
      · rfl
      · exact replaceF_fuel pick n m _ _ (by omega) (by omega)

/-- THEOREM: `replace` (used by every replaced event, incl. `runPrimsR`) is independent of its
fuel: any larger budget gives the same outcome -/
theorem replace_fuel_free (pick : List (Rep ε) → ε → Nat) (rs : List (Rep ε)) (e : ε) (m : Nat)
    (hm : rs.length ≤ m) : replace pick rs e = replaceF pick m rs e :=
  replaceF_fuel pick _ m rs e (Nat.le_refl _) hm

end CR

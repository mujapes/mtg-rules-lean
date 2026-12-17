import CR.CovW2_K22
import CR.FreeCast

/-!
# W2 K22 (part 3): alternative-cost keywords of the cost-keyword table with their text variants;
# casting without paying the mana cost; entwine's order of modes

* `ckTable` (R100) offers overload, awaken and bestow as alternative costs of the object (KwR100a.alt_offered);
  the W2 coupling gate (Rules.mOK = CovW2_K22.paidVariant) makes the spell the keyword's variant of its
  text exactly when that cost is chosen.
* a cast under a "cast it without paying its mana cost" permission (Game.fcast: the suspend and rebound
  triggers' casts, 608.2g) costs exactly the additional costs chosen, chooses no other alternative cost
  and has X = 0 (FreeCast).

-/
namespace CR.CovW2_K22c
open CR CR.Gm CR.GameValid CR.GameValidAll CR.CovW2_K22

theorem ck_alt (f : Nat) (h : f = ckOverload ∨ f = ckAwaken ∨ f = ckBestow) : ∃ r, ckTable f = some r ∧ r.kind = .alt := by
  rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

/-- SCHEMA: an alternative-cost keyword (flag f, parameter p) on the object whose text variant is coupled
to it: the keyword's cost is offered at some index j after the card's own alternative costs, and with the
coupling gate the variant (odd mode) needs it and the plain text can't be cast with it -/
theorem alt_variant (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) adds dv fd (o : GO) (f p : Nat)
    (hm : (f, p) ∈ o.p.kwp) (hf : f = ckOverload ∨ f = ckAwaken ∨ f = ckBestow)
    (hd : s.cc.c.ps.stepDone = false) (hfc : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    ∃ (r : CostKw) (j : Nat), ((ckR R o).alts o.p.name)[j]? = some (r.cost p) ∧ costChoiceOK (ckR R o) o.p.name (some j) [] = true ∧
      (R.mOK o.p.name = paidVariant (altPaidP j) →
        (md % 2 = 1 → ∀ alt, alt ≠ some j → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
        (md % 2 = 0 → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg (some j) adds dv fd) = s)) := by
  obtain ⟨r, ht, hk⟩ := ck_alt f hf
  obtain ⟨j, _, hj, hc⟩ := KwR100a.alt_offered R o f p r hm ht hk
  refine ⟨r, j, hj, hc, fun hR => ⟨fun h1 alt h2 => (awaken_target R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o j hR hd hfc).1 h1 h2,
    fun h1 => (awaken_target R ctr cpy dest tgt legal X a s i md x tg (some j) adds dv fd o j hR hd hfc).2 h1 rfl⟩⟩

/-- THEOREM (702.96a): overload: "you may pay [cost] rather than its mana cost" (offered as an alternative
cost) and, if it is paid, the spell is its overloaded text ("each" for "target"); not paid, never -/
theorem overload_def (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) adds dv fd (o : GO) (p : Nat)
    (hm : (ckOverload, p) ∈ o.p.kwp)
    (hd : s.cc.c.ps.stepDone = false) (hfc : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    ∃ (r : CostKw) (j : Nat), ((ckR R o).alts o.p.name)[j]? = some (r.cost p) ∧ costChoiceOK (ckR R o) o.p.name (some j) [] = true ∧
      (R.mOK o.p.name = paidVariant (altPaidP j) →
        (md % 2 = 1 → ∀ alt, alt ≠ some j → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
        (md % 2 = 0 → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg (some j) adds dv fd) = s)) :=
  alt_variant R ctr cpy dest tgt legal X a s i md x tg adds dv fd o ckOverload p hm (.inl rfl) hd hfc

/-- THEOREM (702.113a): awaken N: its cost is offered as an alternative cost; the "put N +1/+1 counters on
target land you control" part is the paid variant of the text, cast exactly when the awaken cost is paid -/
theorem awaken_def (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) adds dv fd (o : GO) (p : Nat)
    (hm : (ckAwaken, p) ∈ o.p.kwp)
    (hd : s.cc.c.ps.stepDone = false) (hfc : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    ∃ (r : CostKw) (j : Nat), ((ckR R o).alts o.p.name)[j]? = some (r.cost p) ∧ costChoiceOK (ckR R o) o.p.name (some j) [] = true ∧
      (R.mOK o.p.name = paidVariant (altPaidP j) →
        (md % 2 = 1 → ∀ alt, alt ≠ some j → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
        (md % 2 = 0 → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg (some j) adds dv fd) = s)) :=
  alt_variant R ctr cpy dest tgt legal X a s i md x tg adds dv fd o ckAwaken p hm (.inr (.inl rfl)) hd hfc

/-- THEOREM (702.103a): bestow: as you cast it you may choose to cast it bestowed, paying the bestow cost
(an alternative cost) rather than its mana cost; the bestowed variant (an Aura spell with enchant
creature and its target) is cast exactly when that cost is paid -/
theorem bestow_def (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) adds dv fd (o : GO) (p : Nat)
    (hm : (ckBestow, p) ∈ o.p.kwp)
    (hd : s.cc.c.ps.stepDone = false) (hfc : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    ∃ (r : CostKw) (j : Nat), ((ckR R o).alts o.p.name)[j]? = some (r.cost p) ∧ costChoiceOK (ckR R o) o.p.name (some j) [] = true ∧
      (R.mOK o.p.name = paidVariant (altPaidP j) →
        (md % 2 = 1 → ∀ alt, alt ≠ some j → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
        (md % 2 = 0 → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg (some j) adds dv fd) = s)) :=
  alt_variant R ctr cpy dest tgt legal X a s i md x tg adds dv fd o ckBestow p hm (.inr (.inr rfl)) hd hfc

/-! ## casting without paying the mana cost (suspend's and rebound's casts) -/

/-- SCHEMA (118.9, 601.2b, 608.2g): a cast under a permission to cast it without paying its mana cost: the
total cost is exactly the additional costs chosen, no other alternative cost may be chosen and X is 0 -/
theorem free_cast_rules (R : Rules) (g : Game) (pl i nm x : Nat) (alt : Option Nat) (adds : List Nat)
    (hfree : freePriceFor g pl i = true) :
    costCast R (freePriceFor g pl i) nm alt adds nm = adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) zeroCost ∧
    (freeChoiceOK (frL g pl i) x alt = true → alt = none ∧ x = 0) := by
  refine ⟨by rw [hfree]; exact FreeCast.free_cost R nm alt adds, fun h => ?_⟩
  simp only [freeChoiceOK, frL, hfree, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at h
  exact h

/-- THEOREM (702.62d): casting a spell as an effect of its suspend ability ("cast it without paying its
mana cost", a permission of the resolving trigger) follows the alternative-cost rules: no other
alternative cost, X = 0, the additional costs chosen are still paid -/
theorem suspend_cast (R : Rules) (g : Game) (pl i nm x : Nat) (alt : Option Nat) (adds : List Nat)
    (hfree : freePriceFor g pl i = true) :
    costCast R (freePriceFor g pl i) nm alt adds nm = adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) zeroCost ∧
    (freeChoiceOK (frL g pl i) x alt = true → alt = none ∧ x = 0) :=
  free_cast_rules R g pl i nm x alt adds hfree

/-- THEOREM (702.88b): casting a spell as an effect of its rebound ability (from exile, without paying its
mana cost) likewise -/
theorem rebound_cast (R : Rules) (g : Game) (pl i nm x : Nat) (alt : Option Nat) (adds : List Nat)
    (hfree : freePriceFor g pl i = true) :
    costCast R (freePriceFor g pl i) nm alt adds nm = adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) zeroCost ∧
    (freeChoiceOK (frL g pl i) x alt = true → alt = none ∧ x = 0) :=
  free_cast_rules R g pl i nm x alt adds hfree

end CR.CovW2_K22c

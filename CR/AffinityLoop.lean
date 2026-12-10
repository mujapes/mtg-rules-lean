import CR.GameValidAllP5
/-!
# 601.2f cost reductions and 702.41 affinity on the loop's castC (R27)

The loop's cast input (`FIn.castC`) pays `castR s R nm x k`: the chosen base cost (mana cost or one
alternative, incl. {3} face down), additional costs, X (`costX`), and LAST the reductions in force
`k = R.cred g pl nm` (601.2f), through `redC`: only the generic part, never below zero.
* 702.41a affinity for [quality]: the reduction is the number of permanents the caster controls with
  that quality now (`affN`, layer-2 controller `ctlLive`); `affinityR` is the card data
* 702.41b several instances are cumulative: reductions add up (redC_twice)
* 601.2f colored requirements are never reduced (redC_colored); generic never negative
  (redC_generic, truncated subtraction); other cards untouched (redC_other); no reduction = the
  old cost (redC_zero)
-/
namespace CR.AffinityLoop
open CR CR.Gm CR.GameValid CR.GameValidAll

theorem redC_generic (k nm : Nat) (c : Nat → Cost) : (redC k nm c nm).generic = (c nm).generic - k := by
  simp [redC, totalCost]

theorem redC_colored (k nm : Nat) (c : Nat → Cost) : (redC k nm c nm).colored = (c nm).colored := by
  simp [redC, totalCost]

theorem redC_other (k nm n : Nat) (c : Nat → Cost) (h : n ≠ nm) : redC k nm c n = c n := by
  simp [redC, h]

theorem redC_zero (nm : Nat) (c : Nat → Cost) : redC 0 nm c = c := by
  funext n; by_cases h : n = nm
  · subst h; simp [redC, totalCost]
  · simp [redC, h]

/-- 702.41b: two reductions are one reduction by their sum -/
theorem redC_twice (a b nm : Nat) (c : Nat → Cost) : redC a nm (redC b nm c) = redC (b + a) nm c := by
  funext n; by_cases h : n = nm
  · subst h; simp [redC, totalCost, Nat.sub_sub]
  · simp [redC, h]

/-- the cost the loop's cast pays for the card cast: X first, reductions last (601.2f) -/
theorem castR_cost (s : FC) (R : Rules) (nm x k : Nat) :
    (castR s R nm x k).cost nm = totalCost (costX R nm x nm) 0 k := by
  simp [castR, redC]

/-! ## 702.41a affinity -/

/-- the number of permanents pl controls now (layer 2) with quality q -/
def affN (q : GO → Bool) (g : Game) (pl : Nat) : Nat :=
  (g.objs.filter (fun o => onBf o && ctlLive g o == pl && q o)).length

/-- card data: card nm has "affinity for q" (on top of the reductions already in force) -/
def affinityR (R : Rules) (nm : Nat) (q : GO → Bool) : Rules :=
  { R with cred := fun g pl n => if n = nm then R.cred g pl n + affN q g pl else R.cred g pl n }

/-- THEOREM (702.41a): casting a card with affinity for q, the reduction counts exactly what the
caster controls with q now (plus any other reduction already in force) -/
theorem affinity_red (R : Rules) (nm : Nat) (q : GO → Bool) (g : Game) (pl : Nat) :
    (affinityR R nm q).cred g pl nm = R.cred g pl nm + affN q g pl := by
  simp [affinityR]

/-- other cards get no affinity reduction -/
theorem affinity_other (R : Rules) (nm n : Nat) (q : GO → Bool) (g : Game) (pl : Nat) (h : n ≠ nm) :
    (affinityR R nm q).cred g pl n = R.cred g pl n := by
  simp [affinityR, h]

/-- THEOREM (702.41a + 601.2f): with no other reduction, the generic mana paid for the affinity
card is its generic cost with X minus the count, never below zero; colored mana is never reduced -/
theorem affinity_pays (s : FC) (R : Rules) (nm x : Nat) (q : GO → Bool) (g : Game) (pl : Nat)
    (h0 : R.cred g pl nm = 0) :
    ((castR s R nm x ((affinityR R nm q).cred g pl nm)).cost nm).generic = (costX R nm x nm).generic - affN q g pl ∧
    ((castR s R nm x ((affinityR R nm q).cred g pl nm)).cost nm).colored = (costX R nm x nm).colored := by
  rw [castR_cost, affinity_red, h0, Nat.zero_add]
  exact ⟨by simp [totalCost], rfl⟩

/-- THEOREM (708.4, 702.37c; R28, GAPS 333): a spell cast face down gets no 601.2f reduction from
the name-keyed table, so affinity printed on the card does not reduce its face-down cost {3};
cast face up the table applies as before -/
theorem affinity_fd (R : Rules) (nm : Nat) (q : GO → Bool) (g : Game) (pl n : Nat) :
    credFD (affinityR R nm q) true g pl n = 0 := credFD_fd _ _ _ _

theorem affinity_up (R : Rules) (nm : Nat) (q : GO → Bool) (g : Game) (pl : Nat) :
    credFD (affinityR R nm q) false g pl nm = R.cred g pl nm + affN q g pl := affinity_red R nm q g pl

/-- the face-down cast's cost after reductions: exactly the unreduced cost -/
theorem redC_fd (R : Rules) (g : Game) (pl nm : Nat) (cost : Nat → Cost) (n : Nat) :
    redC (credFD R true g pl nm) nm cost n = redC 0 nm cost n := rfl

end CR.AffinityLoop

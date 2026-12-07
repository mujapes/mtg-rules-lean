import CR.KwColour
/-!
# 702.21a "Ward—[cost]" in general form (GAPS 137)

A ward instance's parameter k names a cost `R.wcost k : List WPart` (card data): any list of
mana (a full mana cost, 601.2f), pay N life (119.4), discard a card (701.9), sacrifice a
permanent with a quality (701.21, `Qual.hits`). Payment (`wardPay`, on the completed round of
passes with the unpaid trigger on top) is the choice of the controller of the spell/ability the
trigger names: whether (`R.wpay`) and which objects (`R.wpick`, one per discard/sacrifice part).
Parts are paid in order, each checked against the state the earlier ones left (`wpay`); any
part that can't be paid voids the whole payment (118.3), the trigger stays unpaid and counters.
Every action is an ordinary effect (`PayE`: life prim, `.first` from hand, `.leave` from the
battlefield), so all whole-game theorems cover the payment (`wardPay_inv`, `wardPay_v6`,
`wardPay_seats`, `wardPay_out`, AR/DR/PT unchanged).
-/
namespace CR.WardCost
open CR CR.Gm CR.GameValid CR.GameValidStack CR.KwColour

/-! ## all-or-nothing -/

/-- THEOREM (118.3): a part that can't be paid in any state makes the whole cost unpayable,
wherever it sits in the list -/
theorem wpay_part_fails (pl : Nat) (p : WPart) (hp : ∀ g m ids, wpstep pl g m ids p = none) :
    ∀ (ps1 ps2 : List WPart) (g : Game) (m : Mana) (ids : List Nat), wpay pl (ps1 ++ p :: ps2) g m ids = none
  | [], ps2, g, m, ids => by simp [wpay, hp]
  | q :: ps1, ps2, g, m, ids => by
    simp only [List.cons_append, wpay]; split
    · exact wpay_part_fails pl p hp ps1 ps2 _ _ _
    · rfl

/-- THEOREM (118.3): a part that can't be paid at the moment it comes up voids the payment -/
theorem wpay_stops (pl : Nat) (p : WPart) (ps : List WPart) (g : Game) (m : Mana) (ids : List Nat)
    (h : wpstep pl g m ids p = none) : wpay pl (p :: ps) g m ids = none := by simp [wpay, h]

/-- paying one part then the rest -/
theorem wpay_cons (pl : Nat) (p : WPart) (ps : List WPart) (g : Game) (m : Mana) (ids : List Nat)
    (e : EffI) (m' : Mana) (r : List Nat) (h : wpstep pl g m ids p = some (e, m', r)) :
    wpay pl (p :: ps) g m ids = wpay pl ps (e.run g) m' r := by simp [wpay, h]

/-- 119.4: N life can't be paid with less than N life -/
theorem life_short (pl n : Nat) (g : Game) (m : Mana) (ids : List Nat) (h : lifeAt g pl < n) :
    wpstep pl g m ids (.life n) = none := by
  simp only [wpstep]; rw [if_neg (by simp only [decide_eq_true_eq]; omega)]

/-- 601.2g/h: mana the pool doesn't cover can't be paid -/
theorem mana_short (pl : Nat) (k : Cost) (g : Game) (m : Mana) (ids : List Nat) (h : pay m k = none) :
    wpstep pl g m ids (.mana k) = none := by simp [wpstep, h]

/-- 118.3: a discard needs the picked card in the payer's hand; no pick = unpayable -/
theorem discard_missing (pl i : Nat) (g : Game) (m : Mana) (r : List Nat) (h : inHand g pl i = false) :
    wpstep pl g m (i :: r) .discard = none := by simp [wpstep, h]

/-- 118.3: a sacrifice needs a picked permanent the payer controls with the quality -/
theorem sac_missing (pl q i : Nat) (g : Game) (m : Mana) (r : List Nat) (h : sacOK g pl q i = false) :
    wpstep pl g m (i :: r) (.sac q) = none := by simp [wpstep, h]

theorem no_pick (pl q : Nat) (g : Game) (m : Mana) :
    wpstep pl g m [] .discard = none ∧ wpstep pl g m [] (.sac q) = none := ⟨rfl, rfl⟩

/-- THEOREM (118.3): with no cards in hand a cost with a discard is never paid -/
theorem empty_hand_never (pl : Nat) (ps1 ps2 : List WPart) (g : Game) (m : Mana) (ids : List Nat)
    (hp : ∀ g' m' ids', wpstep pl g' m' ids' .discard = none) : wpay pl (ps1 ++ .discard :: ps2) g m ids = none :=
  wpay_part_fails pl .discard hp ps1 ps2 g m ids

/-! ## the payment's effects are exactly the cost's parts -/

/-- a mana part touches only the pool: exactly `pay` (601.2h) -/
theorem part_mana (pl : Nat) (k : Cost) (g : Game) (m m' : Mana) (ids : List Nat) (h : pay m k = some m') :
    wpstep pl g m ids (.mana k) = some (.prims 0 [], m', ids) ∧ (EffI.prims 0 []).run g = g := by
  simp [wpstep, h, EffI.run, runPrims]

/-- a life part: the payer's life changes by exactly -N (one lifeChg event, 119.3), nothing else -/
theorem part_life (pl n : Nat) (g : Game) (m : Mana) (ids : List Nat) (h : (n : Int) ≤ lifeAt g pl) :
    wpstep pl g m ids (.life n) = some (.prims 0 [.life pl (-(n : Int))], m, ids) ∧
    (EffI.prims 0 [.life pl (-(n : Int))]).run g =
      (if (-(n : Int)) = 0 then g else { Gm.setLife g pl (-(n : Int)) with evs := g.evs ++ [.lifeChg pl (-(n : Int))] }) := by
  refine ⟨by simp [wpstep, h], rfl⟩

/-- a discard part: exactly the general discard (701.9) of the picked card -/
theorem part_discard (pl i : Nat) (g : Game) (m : Mana) (r : List Nat) (h : inHand g pl i = true) :
    wpstep pl g m (i :: r) .discard = some (.first (fun o => o.p.id == i && isZ .hand pl o) .graveyard, m, r) ∧
    (EffI.first (fun o => o.p.id == i && isZ .hand pl o) .graveyard).run g = Gm.discard g pl i := by
  refine ⟨by simp [wpstep, h], ?_⟩
  simp only [EffI.run, Gm.discard]
  rw [if_neg (by simp)]
  congr 1; funext o
  cases hz : o.zone <;> simp [nbf, isZ, hz] <;> rfl

/-- a sacrifice part: exactly the picked permanent (controlled by the payer, with the quality)
moved from the battlefield to its owner's graveyard (701.21a) -/
theorem part_sac (pl q i : Nat) (g : Game) (m : Mana) (r : List Nat) (h : sacOK g pl q i = true) :
    wpstep pl g m (i :: r) (.sac q) = some (.leave i .graveyard, m, r) ∧
    (EffI.leave i .graveyard).run g = moveBf g i .graveyard := by
  refine ⟨by simp [wpstep, h], ?_⟩
  simp [EffI.run]

/-! ## the loop -/

/-- THEOREM (702.21a, 601.2h): on the completed round with an unpaid ward trigger on top, if
the controller of the named spell/ability chooses to pay and every part can be paid, the pool
and the game become exactly the payment's result and the trigger becomes paid -/
theorem ward_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat)) (g' : Game) (pm : Mana)
    (hst : c.ps.s.stack = x :: rest) (hround : ¬ c.ps.passes + 1 < R.table.n) (hw : isWard x = true)
    (hu : wardCostOf x ≠ wardN - 1) (hc : R.wpay x = true)
    (hp : wpay ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) (R.wcost (wardCostOf x)) c.ps.s.g
      (c.pools.getD ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) {}) (R.wpick x) = some (g', pm)) :
    (wardPay R c).pools = c.pools.set ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) pm ∧
      (wardPay R c).ps.s.stack = (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest ∧
      (wardPay R c).ps.s.g = tokGone g' := by
  have hu' : (wardCostOf x != wardN - 1) = true := by simpa using hu
  unfold wardPay
  simp only [hst, hround, decide_false, Bool.not_false, hw, hu', hc, Bool.and_self, ite_true, hp]
  simp

/-- THEOREM (702.21a): not paying leaves everything as it was; the trigger then counters -/
theorem ward_no_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest) (hc : R.wpay x = false) : wardPay R c = c := by
  unfold wardPay; simp [hst, hc]

/-- THEOREM (118.3 + 702.21a): an unpayable cost counts as not paid: nothing at all changes
(no partial payment) and the trigger stays unpaid -/
theorem ward_cant_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest)
    (hp : wpay ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) (R.wcost (wardCostOf x)) c.ps.s.g
      (c.pools.getD ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) {}) (R.wpick x) = none) :
    wardPay R c = c := by
  unfold wardPay; simp only [hst]; split
  · simp only [hp]
  · rfl

/-- THEOREM (118.3 + 702.21a): if any part of the cost can never be paid, ward is never paid:
wardPay changes nothing, whatever the choices -/
theorem ward_part_unpayable (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest) (p : WPart) (ps1 ps2 : List WPart)
    (hk : R.wcost (wardCostOf x) = ps1 ++ p :: ps2)
    (hp : ∀ g m ids, wpstep ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) g m ids p = none) :
    wardPay R c = c :=
  ward_cant_pay R c x rest hst (by rw [hk]; exact wpay_part_fails _ p hp ps1 ps2 _ _ _)

/-- THEOREM (702.21a): the paid trigger resolves doing nothing; the unpaid one counters
(restated from KwColour for the general cost: the cost does not enter resolution) -/
theorem ward_resolution (tbl dest tgt legal) (s : WG) (a sid k : Nat) :
    effT tbl dest tgt legal (a, wardRaw sid (wardN - 1)) s = s ∧
    effT tbl dest tgt legal (a, wardKey (ecode (sid, 0)) k) s = counterWG s sid :=
  ⟨ward_paid_nothing tbl dest tgt legal s a sid, ward_unpaid_counters tbl dest tgt legal s a sid k⟩

/-- the default card data reads parameter k as "ward {k}" -/
theorem wcost_default (k : Nat) (R : Rules) (h : R.wcost = fun k => [.mana ⟨{}, k⟩]) :
    R.wcost k = [.mana ⟨{}, k⟩] := by rw [h]

end CR.WardCost

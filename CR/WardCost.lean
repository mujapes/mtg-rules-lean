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
Every action is an ordinary effect (`PayE`: life prim, `.first` from hand, `.sacrifice` of a
battlefield), so all whole-game theorems cover the payment (`wardPay_inv`, `wardPay_v6`,
`wardPay_seats`, `wardPay_out`, AR/DR/PT unchanged).
-/
namespace CR.WardCost
open CR CR.Gm CR.GameValid CR.GameValidStack CR.KwColour

/-! ## all-or-nothing -/

/-- THEOREM (118.3): a part that can't be paid in any state makes the whole cost unpayable,
wherever it sits in the list -/
theorem wpay_part_fails (pl src : Nat) (p : WPart) (hp : ∀ g m ids, wpstep pl g m ids (p.at g src pl) = none) :
    ∀ (ps1 ps2 : List WPart) (g : Game) (m : Mana) (ids : List Nat), wpay pl src (ps1 ++ p :: ps2) g m ids = none
  | [], ps2, g, m, ids => by simp [wpay, hp]
  | q :: ps1, ps2, g, m, ids => by
    simp only [List.cons_append, wpay]; split
    · exact wpay_part_fails pl src p hp ps1 ps2 _ _ _
    · rfl

/-- THEOREM (118.3): a part that can't be paid at the moment it comes up voids the payment -/
theorem wpay_stops (pl src : Nat) (p : WPart) (ps : List WPart) (g : Game) (m : Mana) (ids : List Nat)
    (h : wpstep pl g m ids (p.at g src pl) = none) : wpay pl src (p :: ps) g m ids = none := by simp [wpay, h]

/-- paying one part then the rest -/
theorem wpay_cons (pl src : Nat) (p : WPart) (ps : List WPart) (g : Game) (m : Mana) (ids : List Nat)
    (e : EffI) (m' : Mana) (r : List Nat) (h : wpstep pl g m ids (p.at g src pl) = some (e, m', r)) :
    wpay pl src (p :: ps) g m ids = wpay pl src ps (e.run g) m' r := by simp [wpay, h]

/-- 119.4: N life can't be paid with less than N life -/
theorem life_short (pl n : Nat) (g : Game) (m : Mana) (ids : List Nat) (hn : n ≠ 0) (h : lifeAt g pl < n) :
    wpstep pl g m ids (.life n) = none := by
  have hshort : ¬ (n : Int) ≤ lifeAt g pl := by omega
  simp [wpstep, hn, hshort]

/-- 119.4: a zero-life ward part succeeds without a life event. -/
theorem life_zero (pl : Nat) (g : Game) (m : Mana) (ids : List Nat)
    (ps : List WPart) (src : Nat) :
    wpay pl src (.life 0 :: ps) g m ids = wpay pl src ps g m ids := by
  simp [wpay, WPart.at, wpstep, EffI.run, runPrims, prim]

/-- 107.4f: a mana-only ward payment cannot waive a Phyrexian symbol. -/
theorem ward_phy_short (pl : Nat) (k : Cost) (g : Game) (m : Mana) (ids : List Nat)
    (h : m.total < k.phy.total) : wpstep pl g m ids (.mana k) = none := by
  simp [wpstep, pay_allMana_phy_short m k h]

/-- 601.2g/h: mana the pool doesn't cover can't be paid -/
theorem mana_short (pl : Nat) (k : Cost) (g : Game) (m : Mana) (ids : List Nat) (h : pay m k.allMana = none) :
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
theorem empty_hand_never (pl src : Nat) (ps1 ps2 : List WPart) (g : Game) (m : Mana) (ids : List Nat)
    (hp : ∀ g' m' ids', wpstep pl g' m' ids' .discard = none) : wpay pl src (ps1 ++ .discard :: ps2) g m ids = none :=
  wpay_part_fails pl src .discard hp ps1 ps2 g m ids

/-! ## the payment's effects are exactly the cost's parts -/

/-- a mana part touches only the pool: exactly `pay` (601.2h) -/
theorem part_mana (pl : Nat) (k : Cost) (g : Game) (m m' : Mana) (ids : List Nat) (h : pay m k.allMana = some m') :
    wpstep pl g m ids (.mana k) = some (.prims 0 [], m', ids) ∧ (EffI.prims 0 []).run g = g := by
  simp [wpstep, h, EffI.run, runPrims]

/-- a life part: the payer's life changes by exactly -N (one lifeChg event, 119.3), nothing else -/
theorem part_life (pl n : Nat) (g : Game) (m : Mana) (ids : List Nat) (h : (n : Int) ≤ lifeAt g pl) (hv : liveP g pl = true)
    (hc : ReplGame.traceG g (.prim 0 (.life pl (-(n : Int)))) = []) :
    wpstep pl g m ids (.life n) = some (.prims 0 [.life pl (-(n : Int))], m, ids) ∧
    (EffI.prims 0 [.life pl (-(n : Int))]).run g =
      (if (-(n : Int)) = 0 then g else { Gm.setLife g pl (-(n : Int)) with evs := g.evs ++ [.lifeChg pl (-(n : Int))] }) := by
  refine ⟨by simp [wpstep, h, resolveWardPart_original _ _ _ _ hc], by simp only [EffI.run, runPrims, List.foldl, prim, hv]; simp⟩

/-- a discard part: exactly the general discard (701.9) of the picked card -/
theorem part_discard (pl i : Nat) (g : Game) (m : Mana) (r : List Nat) (h : inHand g pl i = true)
    (ordinary : ReplGame.discardMadness g i = none)
    (hc : ReplGame.traceG g (.move i .hand .graveyard {}) = []) :
    wpstep pl g m (i :: r) .discard = some (discardEffect pl i, m, r) ∧
    (discardEffect pl i).run g = Gm.discard g pl i := by
  refine ⟨by
    simp [wpstep, h, resolveWardDiscard, ordinary, resolveWardPart_original _ _ _ _ hc,
      wardDiscardPayment, ReplGame.hiddenDiscardReveal, hc], ?_⟩
  simp only [discardEffect, EffI.run, Gm.discard, recordDiscard]
  rw [if_neg (by simp), entZ_other _ _ _ (by decide)]
  have hidden (o : GO) :
      (o.zone != .stack && (nbfx .graveyard o && (o.p.id == i && isZ .hand pl o))) = true →
        StickerTrace.keepsStickers o.zone = false := by
    intro selected
    simp only [Bool.and_eq_true, isZ, beq_iff_eq] at selected
    rw [selected.2.2.2.1]; rfl
  rw [StickerClock.renewSelected_hidden_source _ _ _ _ hidden]
  congr 2; funext o
  unfold isZ nbfx fixd nbf
  generalize (o.p.id == i) = a; generalize (holderOf o == pl) = b; generalize o.token = c; generalize o.p.nontrad = d; generalize o.p.nonperm = e
  cases o.zone <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- a sacrifice part: exactly the picked permanent (controlled by the payer, with the quality)
moved from the battlefield to its owner's graveyard, or exile with a finality counter (701.21a, 122.1h) -/
theorem part_sac (pl q i : Nat) (g : Game) (m : Mana) (r : List Nat) (h : sacOK g pl q i = true)
    (hc : ReplGame.traceG g
      (.move i .battlefield (((findBf g i).map (fun o => finAfter o .graveyard)).getD .graveyard) {}) = []) :
    wpstep pl g m (i :: r) (.sac q) = some (.sacrifice i, m, r) ∧
    (EffI.sacrifice i).run g = StickerClock.renewMoved g (sacG g i) := by
  refine ⟨by simp [wpstep, h, resolveWardPart_original _ _ _ _ hc], ?_⟩
  simp [EffI.run, sacZ_id]

/-! ## the loop -/

/-- THEOREM (702.21a, 601.2h): on the completed round with an unpaid ward trigger on top, if
the controller of the named spell/ability chooses to pay and every part can be paid, the pool
and the game become exactly the payment's result and the trigger becomes paid -/
theorem ward_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat)) (g' : Game) (pm : Mana)
    (hst : c.ps.s.stack = x :: rest) (hround : ¬ passesAfterInput R.table.n c.ps < passLimit R.table.n c.ps.s.g) (hw : isWard x = true)
    (hu : wardCostOf x ≠ wardN - 1) (hc : R.wpay x = true)
    (live : (wardPayer c.ps.s x).any (liveP c.ps.s.g) = true)
    (hp : wpay ((wardPayer c.ps.s x).getD 0) x.1 (wardParts R c.ps.s.g x ((wardPayer c.ps.s x).getD 0)) c.ps.s.g
      (c.pools.getD ((wardPayer c.ps.s x).getD 0) {}) (R.wpick x) = some (g', pm))
    (hs : wSnow (wardParts R c.ps.s.g x ((wardPayer c.ps.s x).getD 0)) ≤ snowIn c ((wardPayer c.ps.s x).getD 0)) :
    (wardPay R c).pools = c.pools.set ((wardPayer c.ps.s x).getD 0) pm ∧
      (wardPay R c).ps.s.stack = (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest ∧
      (wardPay R c).ps.s.g = tokGone g' := by
  have hu' : (wardCostOf x != wardN - 1) = true := by simpa using hu
  unfold wardPay
  simp only [hst, hround, decide_false, Bool.not_false, hw, hu', hc, live, Bool.and_self, ite_true, hp, hs]
  simp

/-- THEOREM (702.21a): not paying leaves everything as it was; the trigger then counters -/
theorem ward_no_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest) (hc : R.wpay x = false) : wardPay R c = c := by
  unfold wardPay; simp [hst, hc]

/-- 800.4f: a ward cost stays unpaid when the player who would
pay it has left the game. -/
theorem ward_departed_payer (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (player : Nat) (hst : c.ps.s.stack = x :: rest) (payer : wardPayer c.ps.s x = some player)
    (departed : liveP c.ps.s.g player = false) : wardPay R c = c := by
  simp [wardPay, hst, payer, departed]

/-- THEOREM (118.3 + 702.21a): an unpayable cost counts as not paid: nothing at all changes
(no partial payment) and the trigger stays unpaid -/
theorem ward_cant_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest)
    (hp : wpay ((wardPayer c.ps.s x).getD 0) x.1 (wardParts R c.ps.s.g x ((wardPayer c.ps.s x).getD 0)) c.ps.s.g
      (c.pools.getD ((wardPayer c.ps.s x).getD 0) {}) (R.wpick x) = none) :
    wardPay R c = c := by
  unfold wardPay; simp only [hst]; split
  · simp only [hp]
  · rfl

/-- 614.17b and 702.21a: a prohibited discard leaves the ward trigger unpaid. -/
theorem ward_prohibited_discard (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (i : Nat) (ids : List Nat) (ps : List WPart) (hst : c.ps.s.stack = x :: rest)
    (hk : R.wcost (wardCostOf x) = .discard :: ps) (hp : R.wpick x = i :: ids)
    (ordinary : ReplGame.discardMadness c.ps.s.g i = none)
    (hc : ReplGame.costProhibited c.ps.s.g (.move i .hand .graveyard {}) = true) :
    wardPay R c = c := by
  apply ward_cant_pay R c x rest hst
  rw [wardParts, hk, hp]
  exact wpay_prohibited_discard _ _ i _ _ _ ids ordinary hc

/-- THEOREM (118.3 + 702.21a): if any part of the cost can never be paid, ward is never paid:
wardPay changes nothing, whatever the choices -/
theorem ward_part_unpayable (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest) (p : WPart) (ps1 ps2 : List WPart)
    (hk : R.wcost (wardCostOf x) = ps1 ++ p :: ps2)
    (hp : ∀ g m ids, wpstep ((wardPayer c.ps.s x).getD 0) g m ids
      (p.at c.ps.s.g x.1 ((wardPayer c.ps.s x).getD 0)) = none) :
    wardPay R c = c :=
  ward_cant_pay R c x rest hst (by
    rw [wardParts, hk, List.map_append, List.map_cons]
    apply wpay_part_fails
    intro g m ids
    rw [WPart.at_frozen]
    exact hp g m ids)

/-- THEOREM (702.21a): the paid trigger resolves doing nothing; the unpaid one counters
(restated from KwColour for the general cost: the cost does not enter resolution) -/
theorem ward_resolution (tbl dest tgt legal) (s : WG) (a sid k : Nat) :
    effT tbl dest tgt legal (a, wardRaw sid (wardN - 1)) s = s ∧
    effT tbl dest tgt legal (a, wardKey (ecode (sid, 0)) k) s = counterWG s sid :=
  ⟨ward_paid_nothing tbl dest tgt legal s a sid, ward_unpaid_counters tbl dest tgt legal s a sid k⟩

/-- the default card data reads parameter k as "ward {k}" -/
theorem wcost_default (k : Nat) (R : Rules) (h : R.wcost = fun k => [.mana ⟨{}, k, 0, {}⟩]) :
    R.wcost k = [.mana ⟨{}, k, 0, {}⟩] := by rw [h]

/-! ## 702.21b: the ward loop determines variable parameters as it resolves -/

/-- constants are what they were: a constant X part is exactly the fixed part, in every state -/
theorem manaX_const (g : Game) (src pl n : Nat) : (WPart.manaX (.const n)).at g src pl = .mana ⟨{}, n, 0, {}⟩ := rfl
theorem lifeX_const (g : Game) (src pl n : Nat) : (WPart.lifeX (.const n)).at g src pl = .life n := rfl

/-- 118.13b: for a hybrid symbol in a resolving ward cost, use
the half selected by the payer in the game at payment. -/
theorem wpay_choice_second (g : Game) (src pl key : Nat) (first second : Cost)
    (pool : Mana) (ids : List Nat) (chosen : g.picks (pl, key) = 1) :
    wpay pl src [.manaChoice key first second] g pool ids =
      (pay pool second.allMana).map (g, ·) := by
  simp only [wpay, WPart.at, chosen, wpstep]
  cases pay pool second.allMana <;> rfl

theorem wpay_choice_invalid (g : Game) (src pl key : Nat) (first second : Cost)
    (pool : Mana) (ids : List Nat) (invalid : 2 ≤ g.picks (pl, key)) :
    wpay pl src [.manaChoice key first second] g pool ids = none := by
  generalize h : g.picks (pl, key) = choice at *
  match choice with
  | 0 | 1 => omega
  | _ + 2 => simp [wpay, WPart.at, h, wpstep]

/-- fixed parts are untouched by evaluation, whatever the state -/
theorem at_fixed (g : Game) (src pl : Nat) (p : WPart) (hm : ∀ e, p ≠ .manaX e) (hl : ∀ e, p ≠ .lifeX e)
    (fixed : ∀ key first second, p ≠ .manaChoice key first second) : p.at g src pl = p := by
  cases p with
  | manaX e => exact absurd rfl (hm e)
  | lifeX e => exact absurd rfl (hl e)
  | manaChoice key first second => exact absurd rfl (fixed key first second)
  | _ => rfl

/-- an expression with no variables is the same in every state -/
def _root_.CR.GameValid.KX.closed : KX → Bool
  | .const _ => true
  | .add a b => a.closed && b.closed
  | _ => false

theorem _root_.CR.GameValid.KX.eval_closed (e : KX) (g g' : Game) (src src' pl pl' : Nat) (h : e.closed = true) :
    e.eval g src pl = e.eval g' src' pl' := by
  induction e with
  | const _ => rfl
  | add a b iha ihb =>
    simp only [KX.closed, Bool.and_eq_true] at h
    simp only [KX.eval, iha h.1, ihb h.2]
  | _ => simp [KX.closed] at h

/-- THEOREM (702.1b): the mana a "ward {X}" part takes is X evaluated in the state at the moment
it is paid (after the earlier parts ran), not when ward triggered -/
theorem paid_manaX (pl src : Nat) (e : KX) (g : Game) (m m' : Mana) (ids : List Nat)
    (h : pay m ⟨{}, e.eval g src pl, 0, {}⟩ = some m') :
    wpstep pl g m ids ((WPart.manaX e).at g src pl) = some (.prims 0 [], m', ids) := by
  simp [WPart.at, wpstep, h]

theorem short_manaX (pl src : Nat) (e : KX) (g : Game) (m : Mana) (ids : List Nat)
    (h : pay m ⟨{}, e.eval g src pl, 0, {}⟩ = none) :
    wpstep pl g m ids ((WPart.manaX e).at g src pl) = none := by
  simp [WPart.at, wpstep, h]

/-- THEOREM (702.1b + 119.4): "pay X life" loses exactly X as evaluated at payment, and is
unpayable if the payer's life then is below that X -/
theorem paid_lifeX (pl src : Nat) (e : KX) (g : Game) (m : Mana) (ids : List Nat)
    (h : ((e.eval g src pl : Nat) : Int) ≤ lifeAt g pl)
    (hc : ReplGame.traceG g (.prim 0 (.life pl (-(e.eval g src pl : Int)))) = []) :
    wpstep pl g m ids ((WPart.lifeX e).at g src pl) =
      some (.prims 0 [.life pl (-((e.eval g src pl : Nat) : Int))], m, ids) := by
  simp only [WPart.at]; simp [wpstep, h, resolveWardPart_original _ _ _ _ hc]

theorem short_lifeX (pl src : Nat) (e : KX) (g : Game) (m : Mana) (ids : List Nat)
    (hn : e.eval g src pl ≠ 0)
    (h : lifeAt g pl < ((e.eval g src pl : Nat) : Int)) :
    wpstep pl g m ids ((WPart.lifeX e).at g src pl) = none := by
  simp only [WPart.at]; exact life_short pl _ g m ids hn h

/-- A payment step evaluates an unresolved part in its input state. The ward loop
passes parts already determined by wardParts, so earlier parts cannot change a later X. -/
theorem wpay_reads_now (pl src : Nat) (p : WPart) (ps : List WPart) (g : Game) (m : Mana) (ids : List Nat) :
    wpay pl src (p :: ps) g m ids =
      match wpstep pl g m ids (p.at g src pl) with
      | some (e, m', r) => wpay pl src ps (e.run g) m' r
      | none => none := rfl

/-- THEOREM (702.1b, 702.21a): in the loop, a ward cost whose first part is "{X}" takes from the
payer's pool exactly X evaluated in the game at the completed round of passes (payment time) -/
theorem ward_pays_X_now (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat)) (e : KX) (pm : Mana)
    (hst : c.ps.s.stack = x :: rest) (hround : ¬ passesAfterInput R.table.n c.ps < passLimit R.table.n c.ps.s.g) (hw : isWard x = true)
    (hu : wardCostOf x ≠ wardN - 1) (hc : R.wpay x = true)
    (live : (wardPayer c.ps.s x).any (liveP c.ps.s.g) = true)
    (hk : R.wcost (wardCostOf x) = [.manaX e])
    (hp : pay (c.pools.getD ((wardPayer c.ps.s x).getD 0) {})
      ⟨{}, e.eval c.ps.s.g x.1 ((wardPayer c.ps.s x).getD 0), 0, {}⟩ = some pm) :
    (wardPay R c).pools = c.pools.set ((wardPayer c.ps.s x).getD 0) pm ∧
      (wardPay R c).ps.s.stack = (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest :=
  let r := ward_pay R c x rest (EffI.run (.prims 0 []) c.ps.s.g) pm hst hround hw hu hc live
    (by rw [wardParts, hk]; simp only [List.map_cons, List.map_nil, wpay, WPart.at, wpstep, Cost.allMana, ite_true, hp, Option.map_some, Option.map_none]) (by rw [wardParts, hk]; exact Nat.zero_le _)
  ⟨r.1, r.2.1⟩

/-- THEOREM (702.1b, 702.21a): same for "pay X life": the payer loses X as evaluated at payment -/
theorem ward_pays_lifeX_now (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat)) (e : KX)
    (hst : c.ps.s.stack = x :: rest) (hround : ¬ passesAfterInput R.table.n c.ps < passLimit R.table.n c.ps.s.g) (hw : isWard x = true)
    (hu : wardCostOf x ≠ wardN - 1) (hc : R.wpay x = true)
    (live : (wardPayer c.ps.s x).any (liveP c.ps.s.g) = true)
    (hk : R.wcost (wardCostOf x) = [.lifeX e])
    (hl : ((e.eval c.ps.s.g x.1 ((wardPayer c.ps.s x).getD 0) : Nat) : Int) ≤
      lifeAt c.ps.s.g ((wardPayer c.ps.s x).getD 0))
    (hp : ReplGame.traceG c.ps.s.g (.prim 0 (.life ((wardPayer c.ps.s x).getD 0)
      (-(e.eval c.ps.s.g x.1 ((wardPayer c.ps.s x).getD 0) : Int)))) = []) :
    (wardPay R c).ps.s.g = tokGone ((EffI.prims 0 [.life ((wardPayer c.ps.s x).getD 0)
      (-((e.eval c.ps.s.g x.1 ((wardPayer c.ps.s x).getD 0) : Nat) : Int))]).run c.ps.s.g) :=
  (ward_pay R c x rest _ (c.pools.getD ((wardPayer c.ps.s x).getD 0) {}) hst hround hw hu hc live
    (by rw [wardParts, hk]; simp only [List.map_cons, List.map_nil, wpay, WPart.at, wpstep, hl, if_pos, resolveWardPart_original _ _ _ _ hp, Option.map_some, ite_self]) (by rw [wardParts, hk]; exact Nat.zero_le _)).2.2

/-- THEOREM (702.1b): when X can't be covered at payment time, nothing is paid and the trigger
counters, even if it could have been covered when ward triggered -/
theorem ward_X_short_now (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat)) (e : KX)
    (hst : c.ps.s.stack = x :: rest) (hk : R.wcost (wardCostOf x) = [.manaX e])
    (hp : pay (c.pools.getD ((wardPayer c.ps.s x).getD 0) {})
      ⟨{}, e.eval c.ps.s.g x.1 ((wardPayer c.ps.s x).getD 0), 0, {}⟩ = none) :
    wardPay R c = c :=
  ward_cant_pay R c x rest hst (by rw [wardParts, hk]; simp only [List.map_cons, List.map_nil, wpay, WPart.at, wpstep, Cost.allMana, ite_true, hp, Option.map_some, Option.map_none])

/-- 118.11 and 614.17b for one-shot rows: an ordinary cancellation pays
without moving the card, a redirect moves it, and a prohibition refuses it. -/
private def wardTestCard : GO :=
  { zone := .hand, owner := 0,
    p := { id := 1, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 7 } }

private def wardTestGame (act : Nat) (z : Zone) : Game :=
  { objs := [wardTestCard], pls := [], fresh := 2, ext := fun k =>
    if k = ReplGame.rTag
    then [[-1, 0, 6, 1, ReplGame.zc .hand, ReplGame.zc .graveyard, act, ReplGame.zc z, 0, -1, 1]]
    else [] }

private def wardTestDiscard (act : Nat) (z : Zone) : Option (Game × Mana) :=
  wpay 0 0 [.discard] (wardTestGame act z) {} [1]

example :
    (wardTestDiscard 0 .graveyard).map (fun (g, _) => (g.objs.map (·.zone), g.ext ReplGame.rTag)) =
      some ([.hand], []) := rfl

example :
    (wardTestDiscard 2 .exile).map (fun (g, _) => (g.objs.map (·.zone), g.ext ReplGame.rTag)) =
      some ([.exile], []) := rfl

example : wardTestDiscard 11 .graveyard = none := rfl

private def wardWithHybridChoice (half : Nat) : CS :=
  let spell := { wardTestCard with zone := .stack }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let game : Game :=
    { objs := [spell], pls := [player, player], fresh := 2,
      picks := fun key => if key == (0, 11) then half else 0 }
  let ward := (0, wardKey (ecode (1, 0)) 0)
  { ps := { s := { g := game, stack := [ward, (1, 0)] }, active := 0, holder := 1, passes := 1 },
    pools := [{ r := 1 }, {}] }

private def wardHybridRules : Rules :=
  { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
    cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => true,
    ab := fun _ => [], mab := fun _ => [], main := true, wpay := fun _ => true,
    wcost := fun _ => [.manaChoice 11 { colored := { w := 1 }, generic := 0 }
      { colored := { r := 1 }, generic := 0 }] }

#guard
  let chosen := wardPay wardHybridRules (wardWithHybridChoice 1)
  let wrong := wardPay wardHybridRules (wardWithHybridChoice 0)
  (chosen.pools.getD 0 {}).r == 0 && (wrong.pools.getD 0 {}).r == 1 &&
    chosen.ps.s.stack != wrong.ps.s.stack

end CR.WardCost

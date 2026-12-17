import CR.ReplR8
import CR.KwCompleatedLoop
/-!
# Core item 2, round 10: the closing theorem (614-616 on every input of the loop)

`cost_kinds`: every cost kind that is an event (tap, sacrifice, discard the card, exile it from the graveyard,
life payment, loyalty counters put) is offered to the one replacement step: replaced by nothing, the cost
changes no state (the cost still counts as paid, HOLES R9). Counter removal ({-N} loyalty, player counters,
permanent counters removed) is no event a row pattern names (614 rows: counters PUT, pat 2); mana is no event.

`closing`: the inputs of the loop step (FIn) that are declarations (block, band, protect, order, up, generic
special action) change no zone / damage / counter / life / draw / tap / attach state by their own action; the
others reach those states only through `repl` (with_rows on effects, sbaZ, leaveStack, moveDest / castOK /
saDest, ReplDmg.primGR, replG on attack taps, the cost record): the conjunction below collects the no-state half
over all arguments, `cost_kinds` the cost half.
-/
namespace CR.ReplClose
open CR CR.Gm CR.ReplOne CR.ReplGame CR.GameValid CR.GameValidStack CR.GameValidAll CR.ReplR8

/-- a discard-the-card cost the one step replaced by nothing leaves the game as it is -/
theorem disc_replaced (g : Game) (pl src : Nat) (h : g.sourceCostZ src .graveyard = none) : discSelf g pl src = g := by
  simp [discSelf, h]

/-- a cost moving the card itself (discard / exile from the graveyard) replaced by nothing: no change -/
theorem self_replaced (a : Ab) (g : Game) (pl src : Nat) (h : g.sourceCostZ src (selfZ a) = none)
    (noReveal : (a.forecast && a.zk == 2) = false) : selfCost a g pl src = g := by
  simp [selfCost, h, noReveal]

/-- the discard / exile cost goes where the one step sends it while preserving battlefield entry modifications -/
theorem self_dest (a : Ab) (g : Game) (pl src : Nat) (z : Zone) (h : g.sourceCostZ src (selfZ a) = some z)
    (noReveal : (a.forecast && a.zk == 2) = false) :
    selfCost a g pl src = recordDiscard g (moveActivationSource g (selfQ a pl src) z) pl src ∧
      (z ≠ .stack ∧ z ≠ .outside) :=
  ⟨by simp [selfCost, h, noReveal], Game.sourceCostZ_allowed _ _ _ _ h (by unfold selfZ; split <;> simp)⟩

/-- a life payment the one step replaced by nothing loses no life -/
theorem life_replaced (g : Game) (pl n : Nat) (h : replG g (.prim pl (.life pl (-(2 * n : Int)))) = none) :
    phyLoss g pl n = 0 := by
  simp [phyLoss, h]

/-- a loyalty cost putting counters, replaced by nothing, puts none -/
theorem loy_replaced (g : Game) (src : Nat) (n : Int) (hn : 0 < n)
    (h : replG g (.prim src (.loy src n.toNat)) = none) : loyAmt g src n = 0 := by
  simp [loyAmt, hn, h]

/-- R13 (306.5b, 614.1a): a loyalty cost removing counters ({-N}) is a counters-removed event offered to replG;
replaced by nothing, it removes none -/
theorem loy_remove (g : Game) (src : Nat) (n : Int) (hn : n < 0)
    (h : replG g (.prim src (.unctr src loyCK (-n).toNat)) = none) : loyAmt g src n = 0 := by
  simp [loyAmt, hn, h, show ¬ (0 < n) by omega]

/-- 107.7: an unmodified positive loyalty cost adds the printed number. -/
theorem loy_add_same (g : Game) (src : Nat) (n : Int) (hn : 0 < n)
    (h : replG g (.prim src (.loy src n.toNat)) = some (.prim src (.loy src n.toNat))) :
    loyAmt g src n = n := by
  simp [loyAmt, hn, h, Int.toNat_of_nonneg (Int.le_of_lt hn)]

/-- 107.7: paying the neutral loyalty symbol adds or removes no counters. -/
theorem loy_zero_amount (g : Game) (src : Nat) : loyAmt g src 0 = 0 := by
  simp [loyAmt]

/-- R13: a {-N} cost no row changes removes exactly N -/
theorem loy_remove_same (g : Game) (src : Nat) (n : Int) (hn : n < 0)
    (h : replG g (.prim src (.unctr src loyCK (-n).toNat)) = some (.prim src (.unctr src loyCK (-n).toNat))) :
    loyAmt g src n = n := by
  simp [loyAmt, hn, h, show ¬ (0 < n) by omega]; omega

/-- THEOREM (item 2, cost half): every cost event kind is offered to the one replacement step -/
theorem cost_kinds :
    (∀ (g : Game) t, g.costNoTap t = true → setTap g t true = g) ∧
    (∀ (g : Game) src o, findBf g src = some o → g.costZ src (finZ o) = none → sacSelf g src true = g) ∧
    (∀ (g : Game) pl src, g.sourceCostZ src .graveyard = none → discSelf g pl src = g) ∧
    (∀ (a : Ab) (g : Game) pl src, g.sourceCostZ src (selfZ a) = none →
      (a.forecast && a.zk == 2) = false → selfCost a g pl src = g) ∧
    (∀ (g : Game) (pl n : Nat), replG g (.prim pl (.life pl (-(2 * n : Int)))) = none → phyLoss g pl n = 0) ∧
    (∀ (g : Game) src (n : Int), 0 < n → replG g (.prim src (.loy src n.toNat)) = none → loyAmt g src n = 0) ∧
    (∀ (g : Game) src (n : Int), n < 0 → replG g (.prim src (.unctr src loyCK (-n).toNat)) = none → loyAmt g src n = 0) :=
  ⟨cost_tap_replaced, cost_sac_replaced, disc_replaced, self_replaced, life_replaced, loy_replaced, loy_remove⟩

/-- THEOREM (item 2, declaration half): the declarations among the loop's inputs change no replaceable state
by their own action (509.1, 702.22c, 310.12a, 603.3b, 708.8, 116.2 under SActPure) -/
theorem closing_no_state :
    (∀ R ctr cpy dest tgt legal X dp B (s : CC), (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).c = s.c) ∧
    (∀ R ctr cpy dest tgt legal X ap bs (s : CC), (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s).c = s.c) ∧
    (∀ R ctr cpy dest tgt legal X who b pl (s : CC),
      evState (CMove.apply0 R ctr cpy dest tgt legal X (.protect who b pl) s).c.ps.s.g = evState s.c.ps.s.g) ∧
    (∀ (g : Game) pl rk ch, evState (setOrd g pl rk ch) = evState g) ∧
    (∀ (g : Game) i, evState (upG g i) = evState g) ∧
    (∀ (a : SAct), SActPure a → ∀ pl (g : Game), evState (a.run pl g) = evState g) :=
  ⟨block_no_state, band_no_state, protect_no_state, order_no_state, up_no_state,
   fun a hp pl g => by
     obtain ⟨h1, h2⟩ := sa_no_event_state a hp pl g
     simp only [evState, h1, h2]⟩


/-- THEOREM (616.1b-d on the game's one replacement step): the row replG applies first to an event (ReplRules.
replG_step) has a tier no greater than any row of the game that applies to it: while a control-on-entry row
(tier 2, 616.1b) applies, no copy row (tier 3, 616.1c) or back-face row (tier 4, 616.1d) is applied; while a copy
row applies, no back-face row or other effect (tier 5, 616.1e) is applied first -/
theorem ent_order (g : Game) (e : REv) (c : Rep REv) (cs : List (Rep REv)) (hc : cands (rows g) e = c :: cs)
    (x : Rep REv) (hx : x ∈ rows g) (ha : x.applies e = true) :
    ((c :: cs).getD (pickG g (c :: cs) e) c).tier ≤ x.tier :=
  (ReplRules.first_lowest g e c cs hc).2.2 x hx ha

/-- a stored copy-on-entry row of the game is a tier-3 row, a back-face row tier 4, a control row tier 2 (616.1b-d) -/
theorem copy_tier (r : RRow) (h : r.self = false ∧ r.act = 12) : tierOf r = 3 := by simp [tierOf, h]
theorem back_tier (r : RRow) (h : r.self = false ∧ r.act = 13) : tierOf r = 4 := by simp [tierOf, h]
theorem ctl_tier (r : RRow) (h : r.self = false ∧ r.act = 9) : tierOf r = 2 := by simp [tierOf, h]
end CR.ReplClose

/-! ## R11: 614.10b skip, then act -/
namespace CR.ReplClose
open CR CR.Gm CR.ReplOne CR.ReplGame CR.GameValid CR.GameValidStack CR.GameValidAll

/-- a skip-then-act row (act 14) turns the skip of a step into its source's pending action -/
theorem then_row (r : RRow) (pl st : Nat) (h : r.act = 14) : rwT r (.skip pl st) = some (.act r.src.toNat 2) := by
  simp [rwT, h]

/-- the step is skipped by that outcome (614.10b: "skip ..., then ...") -/
theorem then_skips (src : Nat) : skd (some (.act src 2)) = true := rfl

/-- THEOREM (614.10b on the loop): when the one step turns the skip of the next step into a skip-then-act
outcome, the step is skipped and the pending action of src is recorded in the marks -/
theorem skip_then_pending (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (seat code src : Nat)
    (hseat : skipReplacement (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g
      (pnext R a fs) = some seat)
    (hcode : winningSkipCode (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g
      seat (pnext R a fs).step = some code)
    (hs : replG (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g
      (.skip seat code) = some (.act src 2)) :
    skipsAt R a fs = true ∧ [-1, (src : Int)] ∈ (advStepX R X a fs).ps.s.g.ext skTag := by
  let p := pnext R a fs
  let g := (withXqT (pnextQ R a fs).2 R.table.n p fs).g
  change skipReplacement g p = some seat at hseat
  change winningSkipCode g seat p.step = some code at hcode
  change replG g (.skip seat code) = some (.act src 2) at hs
  have hk : skipsAt R a fs = true := by
    unfold skipsAt
    change (_ || (skipReplacement g p).isSome) = true
    simp [hseat]
  refine ⟨hk, ?_⟩
  rw [ReplR8.skipped_step_marks R X a fs hk]
  change [-1, (src : Int)] ∈ ReplGame.marks g (skipWriteSeat g p) p.step
  simp [skipWriteSeat, hseat, ReplGame.marks, hcode, hs, thenOf]

/-- THEOREM (614.10b on the loop): the first thing of the next step taken is the pending action (card data
X.skThen of its source), with SBAs and triggers after it as after a draw; then the step's own entry -/
theorem then_first (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (src : Nat) (e : EffI)
    (he : X.skThen s.g src = some e) :
    thenW R X p (some src) s = window (wsys R.abil) R.table.n p.active { s with g := e.run s.g } := by
  simp [thenW, he]

end CR.ReplClose

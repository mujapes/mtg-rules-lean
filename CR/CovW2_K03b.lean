import CR.CovW2_K22
import CR.CostReduce
/-!
# W2 K03/K04: modes, optional and alternative costs, reductions and ability timing on the cast and
# activation paths of the loop

* the cast input's announcement check (`choiceOK`: an existing mode, the number of targets that mode
  needs, every target legal) and the W2 mode/cost gate (`Rules.mOK`) for multi-mode choices (one mode
  index stands for a choice of several modes, card data `ms`);
* the total cost (`costA`: base or alternative cost plus the additional costs chosen) and 118.7 reductions;
* the activation path's timing (`actBf`: Ab.sorc).
Quantified over every rules record, loop state and input.
-/
namespace CR.CovW2_K03b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- SCHEMA (601.2b-c): a cast whose announced mode, X or targets fail the announcement check does nothing -/
theorem choice_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : choiceOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv false) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, chR_up, hc,
    Bool.and_false, Bool.false_and]

/-- 406.3b: a failed face-down-exile quality check refuses the cast
under the permission before costs or the card itself are changed. -/
theorem exile_quality_cast_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat)
    (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false)
    (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (he : exileCastQualityOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, he,
    Bool.false_and]

/-- A casting permission with a recorded quality restriction cannot
be used on a face-down exiled card its player cannot look at. -/
theorem unseen_quality_cast_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat)
    (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false)
    (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (exiled : o.zone = .exile) (down : downNow s.cc.c.ps.s.g o.p.id = true)
    (hidden : s.cc.c.ps.s.g.dlook.contains
      (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i, o.p.id) = false)
    (types colors name : Int)
    (quality : [(castPl s.cc.c.ps.s.g s.cc.c.ps.holder i : Int), (o.p.id : Int), types, colors, name] ∈
      s.cc.c.ps.s.g.ext exileCastQualityTag) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  apply exile_quality_cast_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf
  simp only [exileCastQualityOK, exiled, bne_self_eq_false, down, Bool.not_true, Bool.or_self, if_false]
  rw [hidden, Bool.false_and, Bool.or_false]
  let limits := (s.cc.c.ps.s.g.ext exileCastQualityTag).filterMap (fun row =>
    match row with
    | [who, id, t, c, n] =>
      if who == (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i : Int) && id == (o.p.id : Int)
      then some (t, c, n) else none
    | _ => none)
  have present : (types, colors, name) ∈ limits :=
    List.mem_filterMap.mpr ⟨_, quality, by simp⟩
  change limits.isEmpty = false
  cases rows : limits <;> simp_all

/-- 702.5a: an Aura whose announced target fails its enchant restriction
is refused before moving the card or paying costs. -/
theorem enchant_target_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat)
    (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false)
    (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (he : auraTargetsOK s.cc.c.ps.s o (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) false tg = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv false) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, he,
    Bool.and_false, Bool.false_and]

/-- THEOREM (700.2a): a mode can be chosen only if its targets can be chosen legally: a cast announcing a
mode with a target that is not legal now (the loop's rule legalG), or a mode the card does not have, does
nothing -/
theorem illegal_mode (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    ((∃ t ∈ tg, legalG legal s.cc.c.ps.s.g o.p.id t = false) ∨ R.modes o.p.name ≤ md) →
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv false) = s := by
  intro h
  apply choice_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv o hd hf
  rcases h with ⟨t, ht, hl⟩ | hm
  · have : tg.all (legalG legal s.cc.c.ps.s.g o.p.id) = false := List.all_eq_false.mpr ⟨t, ht, by simp [hl]⟩
    simp [choiceOK, resolutionCastRules, this]
  · have : decide (md < (ckR R o).modes o.p.name) = false := by show decide (md < R.modes o.p.name) = false; exact decide_eq_false (Nat.not_lt.mpr hm)
    simp [choiceOK, resolutionCastRules, this]

/-- THEOREM (700.2c, 601.2c): targets are chosen for the mode chosen: a cast whose target list does not
satisfy the chosen mode’s target count does nothing -/
theorem mode_targets (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hn : targetCountOK R o.p.name md tg.length = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv false) = s := by
  apply choice_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv o hd hf
  have hcount : targetCountOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g
      (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) o.p.name md tg.length = false := hn
  simp [choiceOK, hcount]

/-- multi-mode choices: mode index md stands for the list of printed modes ms md; the card may allow the
same mode more than once (dupOK) -/
def modesOK (ms : Nat → List Nat) (dupOK : Bool) (md : Nat) (_alt : Option Nat) (_adds : List Nat) : Bool :=
  dupOK || decide (ms md).Nodup

/-- THEOREM (700.2d): a player can't choose the same mode more than once unless the card says so: a
choice repeating a mode does nothing; with the instruction it is allowed by the gate -/
theorem same_mode_twice (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (ms : Nat → List Nat) (hd : s.cc.c.ps.stepDone = false)
    (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (R.mOK o.p.name = modesOK ms false → ¬ (ms md).Nodup →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    modesOK ms true md alt adds = true :=
  ⟨fun hR hn => CovW2_K22.mode_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, modesOK, hn]),
   by simp [modesOK]⟩

/-- pawprint modes: printed mode j is worth w j pawprints, up to N worth may be chosen -/
def pawOK (ms : Nat → List Nat) (w : Nat → Nat) (N : Nat) (md : Nat) (_alt : Option Nat) (_adds : List Nat) : Bool :=
  decide (((ms md).map w).sum ≤ N)

/-- THEOREM (700.2i, 107.18): a choice of modes whose pawprint worth exceeds the number allowed does
nothing; any choice within it passes the gate (the same mode more than once included) -/
theorem pawprint (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (ms : Nat → List Nat) (w : Nat → Nat) (N : Nat) (hR : R.mOK o.p.name = pawOK ms w N)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (N < ((ms md).map w).sum → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (((ms md).map w).sum ≤ N → R.mOK o.p.name md alt adds = true) :=
  ⟨fun h => CovW2_K22.mode_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, pawOK]; omega),
   fun h => by simp [hR, pawOK, h]⟩

/-! ## costs -/

/-- THEOREM (118.8b, 601.2b): optional additional costs may be declined: the cost choice with no
additional cost is legal whatever the card offers, and then the total cost is the base cost alone -/
theorem optional_declined (R : Rules) (nm : Nat)
    : costChoiceOK R nm none [] = true ∧ costA R nm none [] nm = R.cost nm := by
  simp [costChoiceOK, costA]

/-- THEOREM (118.9d, 601.2f): with an alternative cost j the total cost starts from that alternative
cost, the additional costs chosen are added to it, and the cost reductions (redC, generic, applied last)
reduce that total -/
theorem alt_plus_additional (R : Rules) (nm j : Nat) (adds : List Nat) (k : Cost) (hj : (R.alts nm)[j]? = some k) (red : Nat) :
    costA R nm (some j) adds nm = adds.foldl (fun c j => costPlus c ((R.adds nm).getD j { colored := {}, generic := 0 })) k ∧
    redC red nm (costA R nm (some j) adds) nm = totalCost (costA R nm (some j) adds nm) 0 red := by
  refine ⟨?_, by simp [redC]⟩
  simp [costA, List.getD, hj]

/-- THEOREM (118.7d): reducing a cost by more colorless mana than its colorless component removes the
colorless component and reduces the generic component by the difference -/
theorem colorless_overflow (k : Cost) (n : Nat) (h : k.colored.c ≤ n) :
    (k.redBy { colored := { c := n }, generic := 0 }).colored.c = 0 ∧
    (k.redBy { colored := { c := n }, generic := 0 }).generic = k.generic - (n - k.colored.c) := by
  simp [Cost.redBy, Mana.add, CostReduce.sub6, CostReduce.over6]; omega

/-! ## ability timing on the activation path -/

/-- THEOREM (307.5, 602.5d): an ability that may be activated only as a sorcery is refused unless its
controller has priority in their main phase with an empty stack -/
theorem sorcery_ability (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (ab : Ab)
    (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some ab) (hs : ab.sorc = true)
    (hm : CR.mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    actBf abil m c pl src k cs o = c := by
  unfold actBf; simp [hc, ha, hs, hm]

/-- THEOREM (304.5): "any time they could cast an instant" (no sorcery restriction, not a loyalty
ability): the activation path imposes no timing condition at all (only priority, checked by activate) -/
theorem instant_ability (abil : GO → List Ab) (m m' : Bool) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (ab : Ab)
    (ha : (abil o)[k]? = some ab) (hs : ab.sorc = false) (hl : ab.loy = none) :
    actBf abil m c pl src k cs o = actBf abil m' c pl src k cs o := by
  unfold actBf; simp [ha, hs, hl, CR.mayCast]

/-- 118.7f: the announcement's Phyrexian reduction reduces the
same mana as its ordinary colored equivalent. -/
theorem announced_phy_reduction (name : Nat) (cost : Nat → Cost) (symbols : Mana) :
    redCC { colored := {}, generic := 0, phy := symbols } name cost name =
      redCC { colored := symbols, generic := 0 } name cost name := by
  simp only [redCC, ite_true, CostReduce.phy_symbol_reduction]

/-- The two hybrid halves are distinct announced payments. Each adds
its own mana amounts to the selected cost. -/
theorem hybrid_chosen_half (base first second : Cost) :
    applyHybridChoices base [(first, second)] [0] =
      { costPlus base first with snowS := base.snowS + first.snowS, phy := base.phy.add first.phy } ∧
    applyHybridChoices base [(first, second)] [1] =
      { costPlus base second with snowS := base.snowS + second.snowS, phy := base.phy.add second.phy } :=
  ⟨rfl, rfl⟩

theorem missing_hybrid_choices_refused (R : Rules) (g : Game) (player card name : Nat)
    (faceDown : Bool) (alt : Option Nat) (first second : Cost) (rest : List (Cost × Cost))
    (symbols : activeHybridSymbols R g player card name faceDown alt = (first, second) :: rest)
    (missing : hybridCastSelection g player card = []) :
    hybridCastChoicesOK R g player card name faceDown alt = false := by
  simp [hybridCastChoicesOK, symbols, missing]

end CR.CovW2_K03b

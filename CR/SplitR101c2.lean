import CR.ExtraTurnLoop
import CR.KwEventsLoop
import CR.FaceDownLoop
import CR.KwPlotForetell
import CR.GameCastEv
import CR.Poisonous
import CR.KwCondAlt
import CR.KwKinds
import CR.FaceStep
import CR.PhasingLoop
import CR.KwAddLoop
/-!
# R101c2: own theorems for restated rows (pool C, second import set)
-/
namespace CR.SplitR101c2
open CR CR.Gm CR.GameValid

/-- 702.174g: gift an extra turn: the chosen player gets an extra turn after this one -/
theorem gift_turn_to_chosen (pl opp : Nat) (g : Game) :
    ((ExtraTurnLoop.giftTurnE pl opp).run g).xturns = opp :: g.xturns :=
  (ExtraTurnLoop.giftTurn_run pl opp g).1

/-- 702.174c: giving the gift triggers the giver's "whenever you give a gift" permanents -/
theorem gift_triggers (pl opp : Nat) (g : Game) (o : GO) (hb : onBf o = true) (hc : o.p.ctrl = pl) :
    ∃ e ∈ ((ExtraTurnLoop.giftTurnE pl opp).run g).evs, KwEventsLoop.giftPat o e = true :=
  ⟨.gift pl opp, by rw [(ExtraTurnLoop.giftTurn_run pl opp g).2]; simp,
   by simp [KwEventsLoop.giftPat, hb, hc]⟩

/-- 708.2b: turning a face-down permanent face down does nothing -/
theorem down_again_nothing (g : Game) (i : Nat) (prof kps) (h : (downOf g i).isSome = true) :
    FaceDownLoop.turnDownK g i prof kps = g := by
  simp [FaceDownLoop.turnDownK, h]

/-- 702.108a: prowess does not trigger on a creature spell -/
theorem prowess_not_creature (isC : Nat → Bool) (o : GO) (s n : Nat) (h : isC n = true) :
    prowess isC o (.cast s n o.p.ctrl) = false := by simp [prowess, youCast, h]

/-- 702.70a: poisonous triggers on its combat damage to a player, not on noncombat damage -/
theorem poisonous_combat_only (o : GO) (pl n : Nat) :
    poisonPat o (.dmgPl o.p.id pl n true) = true ∧ poisonPat o (.dmgPl o.p.id pl n false) = false := by
  simp [poisonPat]

/-- 702.173a: freerunning is enabled by combat damage dealt this turn by a qualifying source -/
theorem freerun_after_combat_dmg (evs : List Event) (st : Nat) (was : Nat → Bool) (src pl n : Nat)
    (he : Event.dmgPl src pl n true ∈ evs.drop st) (hw : was src = true) (hn : 0 < n) :
    KwCondAlt.freerunOK evs st was = true :=
  List.any_eq_true.mpr ⟨_, he, by simp [hw, hn]⟩

/-- 702.187a: mayhem's condition: the card was discarded (hand to graveyard) this turn -/
theorem mayhem_discarded (evs : List Event) (st c n : Nat) (he : Event.zone c n .hand .graveyard ∈ evs.drop st) :
    KwCondAlt.discardedThisTurn evs st c = true :=
  List.any_eq_true.mpr ⟨_, he, by simp⟩

/-- 702.2d: deathtouch is read from the characteristics, whatever zone the source is in -/
theorem deathtouch_any_zone (o o' : GO) (h : o.p = o'.p) :
    KwKinds.srcHas o.p SB.Flag.deathtouch = KwKinds.srcHas o'.p SB.Flag.deathtouch :=
  KwKinds.srcHas_zone o o' h _

/-- 702.170c: an effect that plots a card in exile: castable later, at sorcery speed, without paying its mana cost -/
theorem plot_effect (t : Nat) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .exile) = some o) :
    lastRestr ((KwPlotForetell.plotE t).run g) t = some (t, g.cleanups, true, true) ∧
    (o.owner, t, KwPlotForetell.zero) ∈ ((KwPlotForetell.plotE t).run g).lcast := by
  simpa [KwPlotForetell.plotE, EffI.run] using KwPlotForetell.grantR_restr t KwPlotForetell.zero true true g o hf

/-- 702.143d: an effect that makes a card in exile foretold with cost k: castable later for k, any timing it has -/
theorem foretell_effect (t : Nat) (k : Cost) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .exile) = some o) :
    lastRestr ((KwPlotForetell.foretellE t k).run g) t = some (t, g.cleanups, true, false) ∧
    (o.owner, t, k) ∈ ((KwPlotForetell.foretellE t k).run g).lcast := by
  simpa [KwPlotForetell.foretellE, EffI.run] using KwPlotForetell.grantR_restr t k true false g o hf

/-- 710.2: off the battlefield a flip card has only its normal set: no other set can be chosen to cast it -/
theorem flip_only_normal (land : Bool) (o : GO) (k : Nat) (hl : o.lay = Lay.flip) (hk : k ≠ 0) :
    GameValidAll.faceOK land o k = false := by
  cases land <;> simp [GameValidAll.faceOK, hk, hl, Lay.flip, Lay.mdfc, Lay.split, Lay.fuse, Lay.adventure, Lay.omen, Lay.prototype]

/-- 702.26h: a permanent that would phase out both directly and indirectly phases out only indirectly -/
theorem phase_indirect_wins (ap : Nat) (g : Game) (i : Nat) (hi : i ∈ PhasingLoop.indL g ap) :
    i ∉ PhasingLoop.dirL g ap ∧ (i, false) ∈ (GameValidAll.phStep ap g).out := by
  refine ⟨fun h => ?_, ?_⟩
  · have := (List.mem_filter.mp h).2
    simp at this; exact this hi
  · rw [PhasingLoop.phStep_out]; simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨i, hi, rfl⟩

/-- 702.174d: gift a Food: the chosen player creates the token, a new object -/
theorem gift_food_new (pl : Nat) (prof : SB.Perm) (g : Game) (hl : liveP g pl = true) :
    ((KwAddLoop.giftTok pl prof).run g).fresh = g.fresh + 1 ∧
    ∃ x ∈ ((KwAddLoop.giftTok pl prof).run g).objs, x.p.id = g.fresh ∧ x.p.ctrl = pl := by
  refine ⟨KwAddLoop.giftTok_fresh pl prof g hl, ?_⟩
  simp [KwAddLoop.giftTok, EffI.run, onObj, create, hl]
  right; unfold gainCtl; split <;> simp_all [SB.Perm.setF, removeRingBearer]

end CR.SplitR101c2

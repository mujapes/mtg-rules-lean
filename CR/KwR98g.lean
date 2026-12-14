import CR.UNowTie
import CR.DmgLoop
import CR.GameAttack
import CR.GameValidStackP1
import CR.KwParams
import CR.GameStrike
set_option linter.deprecated false
/-!
# R98 BK: keyword rules proved through the loop's own transitions

Static keywords are flag bits read from the object's characteristics (Perm.has) by the functions the
loop calls: the declare-attackers transition (GameAttack.declare, 508.1f tapping) and the dealt-damage
primitive (DmgLoop.primD, 120.3 results). Each theorem below is about the Game state those
transitions produce, for every game state.
-/
namespace CR.KwR98g
open CR CR.Gm

/-- THEOREM (702.20b): declaring attackers leaves every object with vigilance exactly as it was (in
particular an attacking creature with vigilance does not become tapped) -/
theorem vigilance_untouched (r : Decl.Rules Nat) (fa : FA) (A : List Nat) :
    ∀ o ∈ (declare r fa A).fs.ps.s.g.objs, o.p.has SB.Flag.vigil = true → o ∈ fa.fs.ps.s.g.objs := by
  intro o ho hv
  unfold declare at ho
  split at ho
  · simp only [tapIds, List.mem_map] at ho
    obtain ⟨o0, h0, rfl⟩ := ho
    by_cases hi : (onBf o0 && A.contains o0.p.id && !o0.p.has SB.Flag.vigil) = true
    · rw [if_pos hi] at hv ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
      simp [SB.Perm.has] at hv; simp [SB.Perm.has] at hi; rw [hi.2] at hv; cases hv
    · rw [if_neg hi]; exact h0
  · exact ho

/-- the object-level part of a dealt damage event (no lifelink): the damaged permanent gets `hitR` -/
theorem primD_obj (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat) (hl : sp.has SB.Flag.lifelink = false)
    (hn : n ≠ 0) (hp : dmgAt g t = true) :
    (primD sp src g (.dmg t n)).objs = g.objs.map fun o => if o.p.id == t && o.zone == .battlefield then
      { o with p := hitR (witherish sp) (sp.has SB.Flag.deathtouch) n o.p } else o := by
  have hc : ¬(n = 0 ∨ (!dmgAt g t) = true) := by simp [hn, hp]
  simp only [primD]; rw [if_neg hc]; simp only [SB.Perm.has] at hl; simp [hl, onObj]

/-- THEOREM (702.80a): damage from a source with wither to a creature on the battlefield is not marked:
that creature's damage is unchanged and it gets that many minus-one counters, in the resulting game -/
theorem wither_damage (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat) (hw : sp.has SB.Flag.wither = true)
    (hl : sp.has SB.Flag.lifelink = false) (hn : n ≠ 0) (hp : dmgAt g t = true)
    (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = t) (hz : o.zone = .battlefield) (hm : marks o.p = true)
    (hs : shielded o.p = false) :
    ∃ o' ∈ (primD sp src g (.dmg t n)).objs, o'.p.id = t ∧ o'.p.damage = o.p.damage ∧ o'.p.minus = o.p.minus + n := by
  rw [primD_obj sp src g t n hl hn hp]
  refine ⟨_, List.mem_map_of_mem ho, ?_⟩
  have hwi : witherish sp = true := by simp only [SB.Perm.has] at hw; simp [witherish, SB.Perm.has, hw]
  simp [hi, hz, hitR, hs, hurtR, hwi, hm, hurt]
  split <;> simp

/-- THEOREM (702.90c): damage from a source with infect to a creature on the battlefield is not marked:
that creature's damage is unchanged and it gets that many minus-one counters, in the resulting game -/
theorem infect_damage (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat) (hf : sp.has SB.Flag.infect = true)
    (hl : sp.has SB.Flag.lifelink = false) (hn : n ≠ 0) (hp : dmgAt g t = true)
    (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = t) (hz : o.zone = .battlefield) (hm : marks o.p = true)
    (hs : shielded o.p = false) :
    ∃ o' ∈ (primD sp src g (.dmg t n)).objs, o'.p.id = t ∧ o'.p.damage = o.p.damage ∧ o'.p.minus = o.p.minus + n := by
  rw [primD_obj sp src g t n hl hn hp]
  refine ⟨_, List.mem_map_of_mem ho, ?_⟩
  have hwi : witherish sp = true := by simp only [SB.Perm.has] at hf; simp [witherish, SB.Perm.has, hf]
  simp [hi, hz, hitR, hs, hurtR, hwi, hm, hurt]
  split <;> simp

/-- THEOREM (702.90b): damage to a player from a source with infect (no lifelink, no toxic) makes no
player's life total change; the damaged player gets that many poison counters -/
theorem infect_no_life_loss (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool)
    (hi : sp.has SB.Flag.infect = true) (hl : sp.has SB.Flag.lifelink = false) (hn : n ≠ 0)
    (ht : toxOf sp = 0) (hv : liveP g pl = true) (q : Nat) :
    ((primD sp src g (.dmgPl pl n cmb)).pls[q]?).map (·.life) = (g.pls[q]?).map (·.life) ∧
    ((primD sp src g (.dmgPl pl n cmb)).pls[pl]?).map (·.poison) = (g.pls[pl]?).map (·.poison + n) := by
  rw [rd_infect_player sp src g pl n cmb hi hl hn ht hv]
  simp only [infectDamagePlayer, stampSpecialCounter_pls]
  constructor
  · simp only [cdmPls_life, List.getElem?_modify]; split <;> cases g.pls[q]? <;> simp
  · simp only [cdmPls_poison, List.getElem?_modify]; cases g.pls[pl]? <;> simp

/-- THEOREM (702.15b): damage dealt by a lifelink source to a permanent (unshielded, no infect needed)
is followed by its controller's life gain of that much: the event log ends with the damage and then
a life change of +n for the controller -/
theorem lifelink_obj_events (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat)
    (hl : sp.has SB.Flag.lifelink = true) (hn : n ≠ 0) (hp : dmgAt g t = true) (hs : shieldedAt g t = false)
    (hv : liveP g sp.ctrl = true) :
    let after := { onObj g t (fun o => { o with p := hitR (witherish sp) (sp.has SB.Flag.deathtouch) n o.p }) with
      evs := g.evs ++ [.dmgObj src t n] }
    ReplGame.costProhibited after (.prim src (.life sp.ctrl n)) = false →
    (primD sp src g (.dmg t n)).evs = g.evs ++ [.dmgObj src t n, .lifeChg sp.ctrl n] := by
  dsimp only
  intro blocked
  have hc : ¬(n = 0 ∨ (!dmgAt g t) = true) := by simp [hn, hp]
  simp only [primD, if_neg hc, hs, Bool.not_false, Bool.true_and, hl, ite_true]
  simp only [gainFromDamage, Bool.false_eq_true, ite_false]
  rw [blocked]
  simp only [liveP] at hv
  simp [prim, hn, liveP, onObj, hv]


/-! ## Targeting keywords through the loop's target rule (GameValidStack.legalG: card part AND tgtGen) -/
namespace T
open CR.GameValidStack

/-- THEOREM (702.11d): a permanent with hexproof from a quality (live, layer 6) can't be the target of a
spell or ability an opponent controls whose source has that quality -/
theorem hexproof_from (legal : Game → Tgt → Bool) (g : Game) (src t : Nat) (s o : GO) (q : Nat)
    (hs : objById g src = some s) (ho : objById g t = some o) (hc : o.p.ctrl ≠ s.p.ctrl)
    (hq : (SB.Flag.hexproof, q) ∈ kwP6 g o) (hh : Qual.hits g q s.p = true) :
    legalG legal g src (.obj t) = false := by
  have : hexFrom g o s.p = true := List.any_eq_true.mpr ⟨_, hq, by simp [hh]⟩
  simp [legalG, hs, tgtGen, ho, this, hc]

/-- THEOREM (702.18a): a permanent with shroud (live, layer 6) can't be the target of any spell or
ability, whoever controls it; a player with shroud neither -/
theorem shroud_untargetable (legal : Game → Tgt → Bool) (g : Game) (src : Nat) (s : GO)
    (hs : objById g src = some s) :
    (∀ t o, objById g t = some o → hasShroud g o = true → legalG legal g src (.obj t) = false) ∧
    (∀ p, shroudPl g p = true → legalG legal g src (.pl p) = false) := by
  refine ⟨fun t o ho hh => ?_, fun p hp => ?_⟩
  · simp [legalG, hs, tgtGen, ho, hh]
  · simp [legalG, hs, tgtGen, hp]

/-- THEOREM (702.16j): a permanent with protection from everything (quality 0) can't be the target of
any spell or ability -/
theorem prot_everything (legal : Game → Tgt → Bool) (g : Game) (src t : Nat) (s o : GO)
    (hs : objById g src = some s) (ho : objById g t = some o) (hq : (SB.Flag.protection, 0) ∈ kwP6 g o) :
    legalG legal g src (.obj t) = false := by
  have : protFrom g o s.p = true := List.any_eq_true.mpr ⟨_, hq, by simp [Qual.hits]⟩
  simp [legalG, hs, tgtGen, ho, this]

/-- THEOREM (702.16k, PARTIAL: sources the player controls; the owned-but-uncontrolled case is not
modelled): protection from player p stops every spell or ability p controls from targeting it -/
theorem prot_player (legal : Game → Tgt → Bool) (g : Game) (src t p : Nat) (s o : GO)
    (hs : objById g src = some s) (ho : objById g t = some o) (hq : (SB.Flag.protection, 3 + 8 * p) ∈ kwP6 g o)
    (hc : s.p.ctrl = p) :
    legalG legal g src (.obj t) = false := by
  have hm : (3 + 8 * p) % 8 = 3 := by omega
  have hd : (3 + 8 * p) / 8 = p := by omega
  have : protFrom g o s.p = true := List.any_eq_true.mpr ⟨_, hq, by simp [Qual.hits, hm, hd, hc]⟩
  simp [legalG, hs, tgtGen, ho, this]


/-- THEOREM (702.16h): protection from each colour (one instance per colour bit c < 5, quality 5 + 8c)
stops every source with any colour from targeting the permanent -/
theorem prot_each_colour (legal : Game → Tgt → Bool) (g : Game) (src t : Nat) (s o : GO)
    (hs : objById g src = some s) (ho : objById g t = some o)
    (hq : ∀ c < 5, (SB.Flag.protection, 5 + 8 * c) ∈ kwP6 g o) (c : Nat) (hc : c < 5)
    (hcol : (colNow g s.p).testBit c = true) :
    legalG legal g src (.obj t) = false := by
  have hm : (5 + 8 * c) % 8 = 5 := by omega
  have hd : (5 + 8 * c) / 8 = c := by omega
  have : protFrom g o s.p = true := List.any_eq_true.mpr ⟨_, hq c hc, by simp [Qual.hits, hm, hd, hcol]⟩
  simp [legalG, hs, tgtGen, ho, this]

/-- THEOREM (702.11g): hexproof from each colour stops every opponent's source with any colour from
targeting the permanent -/
theorem hex_each_colour (legal : Game → Tgt → Bool) (g : Game) (src t : Nat) (s o : GO)
    (hs : objById g src = some s) (ho : objById g t = some o) (hctl : o.p.ctrl ≠ s.p.ctrl)
    (hq : ∀ c < 5, (SB.Flag.hexproof, 5 + 8 * c) ∈ kwP6 g o) (c : Nat) (hc : c < 5)
    (hcol : (colNow g s.p).testBit c = true) :
    legalG legal g src (.obj t) = false := by
  have hm : (5 + 8 * c) % 8 = 5 := by omega
  have hd : (5 + 8 * c) / 8 = c := by omega
  have : hexFrom g o s.p = true := List.any_eq_true.mpr ⟨_, hq c hc, by simp [Qual.hits, hm, hd, hcol]⟩
  simp [legalG, hs, tgtGen, ho, this, hctl]

/-- THEOREM (702.11e): when o has no live parameterised keyword instances (as after a "loses all
abilities" / loses-hexproof effect, KwParams.loses_all_params) it has no "hexproof from" of any
quality: an opponent's spell can target it as far as hexproof goes -/
theorem lost_hexproof (g : Game) (o : GO) (K : KE) (hK : K ∈ g.kweffs) (hi : K.id = o.p.id)
    (ha : K.alive g = true) (h0 : ∀ x, K.p x = [])
    (hlast : ∀ e ∈ kwPEffsOf g o, e ≠ K.pEff → before K.pEff e = false) (s : SB.Perm) (hP : lsAllP g = []) : hexFrom g o s = false := by
  simp [hexFrom, KwParams.loses_all_params g o K hK hi ha h0 hlast hP]


/-! ## First strike / double strike through the strike flow (GameStrike.stepDealers, 510.4) -/

/-- THEOREM (702.7b): if any damage dealer has first or double strike as the combat damage step
begins, only creatures with first or double strike deal damage in that first step -/
theorem first_step_only_strikers (x : FX) (h0 : x.stage = 0)
    (hany : ∃ c ∈ dealers x.fd.fb, (kwNow (gOf x) c).fs = true ∨ (kwNow (gOf x) c).ds = true)
    (c : Nat) (hc : c ∈ stepDealers x) : (kwNow (gOf x) c).fs = true ∨ (kwNow (gOf x) c).ds = true := by
  have ha : (dealers x.fd.fb).any (fun c => (kwNow (gOf x) c).fs || (kwNow (gOf x) c).ds) = true := by
    obtain ⟨d, hd, hk⟩ := hany; exact List.any_eq_true.mpr ⟨d, hd, by simpa using hk⟩
  simp only [stepDealers, h0, if_true, strikeSteps, ha, List.headD_cons] at hc
  simp only [List.mem_filter, Bool.or_eq_true] at hc; exact hc.2

/-- THEOREM (702.4b): a creature with double strike as the combat damage step begins deals damage in
the first-strike combat damage step -/
theorem double_strike_first (x : FX) (h0 : x.stage = 0) (c : Nat) (hc : c ∈ dealers x.fd.fb)
    (hd : (kwNow (gOf x) c).ds = true) : c ∈ stepDealers x := by
  have ha : (dealers x.fd.fb).any (fun c => (kwNow (gOf x) c).fs || (kwNow (gOf x) c).ds) = true :=
    List.any_eq_true.mpr ⟨c, hc, by simp [hd]⟩
  simp only [stepDealers, h0, if_true, strikeSteps, ha, List.headD_cons]
  simp [hc, hd]

/-- THEOREM (702.4c): a creature that had first or double strike when the first damage step began and
has no double strike when the second begins deals no damage in the second step -/
theorem lost_double_strike (x : FX) (h1 : x.stage ≠ 0) (c : Nat)
    (hk : (kwSnap x c).fs = true ∨ (kwSnap x c).ds = true) (hd : (kwNow (gOf x) c).ds = false) :
    c ∉ stepDealers x := by
  simp only [stepDealers, h1, if_false, strikeSteps]
  split
  · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    intro ⟨_, _, h⟩; rcases hk with hk | hk <;> simp_all
  · simp

end T
end CR.KwR98g

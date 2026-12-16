import CR.UNowTie
import CR.KwParams
import CR.ConsistGame
set_option linter.deprecated false
/-!
# GAPS 137 residual: the loop reads keyword PARAMETERS (kwP6), not flag bits

One quality-matching function, `Game.Qual.hits`, used by every check:
* 702.14c landwalk: `walksVs` in the block gate (`GameBlock.evOK`: DeclGate.blkPairs and the
  .block move of the combat machine)
* 702.16 protection, DEBT: D `GameCombatStep.dealsNow` (both loop damage steps), E
  `GameAttach.attachG`, B `evOK`, T `legalTP6` below (the loop's target rule is a parameter
  `legal` of the machine; this is the wrapper a caller plugs in)
* 702.21 ward: `wardCosts` (one cost per instance) and `wardPat6`, the trigger condition
All read kwP6, so grants (702.1c, KwParams.grantFrom) and "loses all abilities" act on them.
-/
namespace CR.KwLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.DeclGate CR.KwParams CR.DesG

/-! ## landwalk -/

/-- 702.14c: walksVs holds exactly when some live landwalk instance's quality is had by a land
the defending player controls on the battlefield -/
theorem walksVs_iff (g : Game) (o : GO) (dp : Nat) :
    walksVs g o dp = true ↔ ∃ v ∈ kwP6 g o, v.1 = SB.Flag.landwalk ∧
      ∃ l ∈ g.objs, l.zone = .battlefield ∧ l.p.ctrl = dp ∧ l.p.hasType SB.CT.land = true ∧ Qual.hits g v.2 l.p = true := by
  simp [walksVs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- THEOREM (702.14c): an attacker with landwalk X can't be blocked by any creature whose
controller controls an X land -/
theorem landwalk_blocks_nothing (g : Game) (b a : Nat) (ao bo : GO)
    (ha : objById g a = some ao) (hb : objById g b = some bo) (v : Nat × Nat) (hv : v ∈ kwP6 g ao)
    (hk : v.1 = SB.Flag.landwalk) (l : GO) (hl : l ∈ g.objs) (hz : l.zone = .battlefield)
    (hc : l.p.ctrl = bo.p.ctrl) (hland : l.p.hasType SB.CT.land = true) (hq : Qual.hits g v.2 l.p = true) :
    evOK g b a = false := by
  have : walksVs g ao bo.p.ctrl = true := (walksVs_iff g ao _).2 ⟨v, hv, hk, l, hl, hz, hc, hland, hq⟩
  simp [evOK, ha, hb, this]

/-- THEOREM (702.14c, other direction): with no such land, landwalk changes nothing: the
block gate is exactly the protection part -/
theorem landwalk_otherwise (g : Game) (b a : Nat) (ao bo : GO)
    (ha : objById g a = some ao) (hb : objById g b = some bo) (hw : walksVs g ao bo.p.ctrl = false) :
    evOK g b a = !protFrom g ao bo.p := by
  simp [evOK, ha, hb, hw]

/-! ## protection -/

theorem protFrom_iff (g : Game) (o : GO) (s : SB.Perm) :
    protFrom g o s = true ↔ ∃ v ∈ kwP6 g o, v.1 = SB.Flag.protection ∧ Qual.hits g v.2 s = true := by
  simp [protFrom, List.any_eq_true]

/-- THEOREM (702.16e): no creature with a quality the attacker has protection from passes the
block gate -/
theorem prot_blocks_nothing (g : Game) (b a : Nat) (ao bo : GO)
    (ha : objById g a = some ao) (hb : objById g b = some bo) (hp : protFrom g ao bo.p = true) :
    evOK g b a = false := by
  simp [evOK, ha, hb, hp]

/-- THEOREM (702.16d): combat damage from a source the target has protection from is not dealt:
the assignment is dropped from the damage step (both loop variants) -/
theorem prot_no_damage (g : Game) (dealers : List Nat) (src t n : Nat) (asg : List (Nat × Tgt × Nat))
    (h : protDmg g src t = true) :
    damageStep g dealers ((src, .obj t, n) :: asg) = damageStep g dealers asg := by
  simp [damageStep, List.filter_cons, dealsNow, h]

theorem prot_no_damageR (X : RCtx) (g : Game) (dealers : List Nat) (src t n : Nat) (asg : List (Nat × Tgt × Nat))
    (h : protDmg g src t = true) :
    GameValidStack.damageStepR X g dealers ((src, .obj t, n) :: asg) = GameValidStack.damageStepR X g dealers asg := by
  simp [GameValidStack.damageStepR, GameValidStack.combatDamageEvents, List.filter_cons, dealsNow, h]

/-- THEOREM (702.16c): nothing attaches to a permanent with protection from it -/
theorem prot_no_attach (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (hp : protFrom g h o.p = true) : attachG g a t = g := by
  simp [attachG, ho, hh, hp]

/-- 702.16b protection-only wrapper; superseded in the loop by GameValidStack.legalG (CR/TargetRule.lean) -/
def legalTP6 (legalT : Game → Nat → Nat → Bool) (g : Game) (src t : Nat) : Bool :=
  legalT g src t && !protDmg g src t

theorem prot_no_target (legalT) (g : Game) (src t : Nat) (h : protDmg g src t = true) :
    legalTP6 legalT g src t = false := by simp [legalTP6, h]

/-! ## ward -/

theorem wardCosts_iff (g : Game) (o : GO) (c : Nat) :
    c ∈ wardCosts g o ↔ (SB.Flag.ward, c) ∈ kwP6 g o := by
  simp only [wardCosts, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨v, ⟨hv, hk⟩, rfl⟩; rw [← hk]; exact hv
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩

/-- 702.21a: ward (live, any cost) triggers when o becomes the target of something an opponent
controls -/
def wardPat6 (g : Game) : GPat := fun o e =>
  match e with
  | .target _ t c _ => o.p.id == t && !(wardCosts g o).isEmpty && c != o.p.ctrl
  | _ => false

theorem ward6_triggers (g : Game) (o : GO) (s c k ix : Nat) (hw : k ∈ wardCosts g o) (hc : c ≠ o.p.ctrl) :
    wardPat6 g o (.target s o.p.id c ix) = true := by
  have : (wardCosts g o).isEmpty = false := by
    cases h : wardCosts g o with
    | nil => rw [h] at hw; cases hw
    | cons _ _ => rfl
  simp [wardPat6, this, hc]

/-! ## in the combat machine -/

/-- THEOREM (702.14c/702.16e in the loop): a pair the evasion gate refuses is never offered by
the declaration gate -/
theorem evade_not_offered (s : FC) (b a : Nat)
    (h : ∀ d, blkDef s.cc a = some d → declaredBlockEvasion s.cc.c.ps.s.g d b a = false) :
    (b, a) ∉ blkPairs s := by
  intro hm
  obtain ⟨_, d, hd, _, he⟩ := (CR.ConsistGame.mem_blkPairs s b a).1 hm
  rw [h d hd] at he; cases he

/-- THEOREM (702.14c/702.16e in the loop): after the .block move, an attacker in no band is not
blocked by any creature the evasion gate refuses (whatever B was declared) -/
theorem evade_not_blocked (R ctr cpy dest tgt legal X dp B) (s : CC) (b a : Nat)
    (hband : ∀ band ∈ s.bands, a ∉ band)
    (h : ∀ d, blkDef s a = some d →
      declaredBlockEvasion s.c.ps.s.g d b a = false) :
    (b, a) ∉ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk := by
  intro hm
  simp only [CMove.apply0, List.mem_filter] at hm
  have he := hm.1
  simp only [Band.extend, List.mem_flatMap] at he
  obtain ⟨⟨b0, a0⟩, hd, hx⟩ := he
  simp only [blkDecl, menaceKeep] at hd
  have hd' := (List.mem_filter.mp (List.mem_filter.mp hd).1).2
  split at hx
  · rename_i band hf
    have hin := List.mem_of_find?_eq_some hf
    obtain ⟨_, hx', e⟩ := List.mem_map.mp hx
    cases e
    exact hband band hin hx'
  · have e := List.mem_singleton.mp hx
    cases e
    simp only [Bool.and_eq_true, Option.any_eq_true] at hd'
    obtain ⟨d, hd, _, he⟩ := hd'.1
    rw [h d hd] at he
    cases he

/-! ## whatever grants or "loses all abilities" apply -/

/-- THEOREM (702.1c + 702.16e): a live grant of protection variants (e.g. grantFrom), latest in
layer 6 on the attacker, shuts out every blocker one of them hits -/
theorem granted_prot_blocks (g : Game) (b a : Nat) (ao bo : GO) (ha : objById g a = some ao)
    (hb : objById g b = some bo) (K : KE) (vs : List KP) (hK : K ∈ g.kweffs) (hi : K.id = ao.p.id)
    (hal : K.alive g = true) (hp : K.p = grantP vs)
    (hlast : ∀ e ∈ kwPEffsOf g ao, e ≠ K.pEff → before K.pEff e = false)
    (v : KP) (hv : v ∈ vs) (hk : v.1 = SB.Flag.protection) (hq : Qual.hits g v.2 bo.p = true) (hP : lsAllP g = [])
    (unbanned : (keywordBanMask g ao.p.id).testBit v.1 = false) :
    evOK g b a = false :=
  prot_blocks_nothing g b a ao bo ha hb
    ((protFrom_iff g ao bo.p).2 ⟨v, grant_all_variants g ao K vs hK hi hal hp hlast hP v hv unbanned, hk, hq⟩)

/-- THEOREM (613.1f + 702.14/702.16): after a latest "loses all abilities", the attacker evades
nothing, is protected from nothing, and takes all damage -/
theorem loses_all_no_evasion (g : Game) (o : GO) (K : KE) (hK : K ∈ g.kweffs) (hi : K.id = o.p.id)
    (hal : K.alive g = true) (h0 : ∀ x, K.p x = [])
    (hlast : ∀ e ∈ kwPEffsOf g o, e ≠ K.pEff → before K.pEff e = false) (hP : lsAllP g = []) :
    (∀ dp, walksVs g o dp = false) ∧ (∀ s, protFrom g o s = false) ∧ wardCosts g o = [] := by
  have e := loses_all_params g o K hK hi hal h0 hlast hP
  simp [walksVs, protFrom, wardCosts, e]

end CR.KwLoop

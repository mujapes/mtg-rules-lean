import CR.CastCostVariants
import CR.GameValidAllP4
import CR.CovW2_K22
/-!
# Sweep: cast cost parts on the machine (202.4, 702.119b, 702.166a, 702.188a)

The cast input (GameValidAllP4 castC) pays the total cost `costA` (base or alternative cost plus each
additional cost chosen) and, as the cast goes through, carries out the cost parts the card data names
for the new spell: sacrifices (Rules.xsac -> xsList) and returns to hand (Rules.xret -> xrList), each
kept only if the caster still controls it (GameValidP3 xsCast).
-/
namespace CR.CovSweep_Cost
open CR CR.Gm CR.GameValid CR.GameValidAll CR.CastSacCost CR.CastCostVariants

theorem foldl_generic (f : Nat → Cost) : ∀ (adds : List Nat) (c : Cost),
    (adds.foldl (fun c j => costPlus c (f j)) c).generic = c.generic + (adds.map (fun j => (f j).generic)).sum
  | [], c => by simp
  | j :: js, c => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_generic f js]; simp only [costPlus, Cost.add]; omega

/-- THEOREM (202.4): an additional cost isn't part of the mana cost: the cast pays the mana cost plus
each chosen additional cost at the same time (one total), while the card's mana cost and mana value
(Rules.cost/Rules.mv, read by everything else) are untouched by the choice -/
theorem additional_not_mana_cost (R : Rules) (nm : Nat) (adds : List Nat) :
    (costA R nm none adds nm).generic =
      (R.cost nm).generic + (adds.map (fun j => ((R.adds nm).getD j { colored := {}, generic := 0 }).generic)).sum ∧
    (∀ n, n ≠ nm → costA R nm none adds n = R.cost n) ∧
    ({ R with cost := costA R nm none adds } : Rules).mv = R.mv := by
  refine ⟨?_, fun n hn => by simp [costA, hn], rfl⟩
  simp only [costA, if_pos rfl]; exact foldl_generic _ adds _

/-- what a "one permanent with property p" cost choice gives: the cast's kept list has at most that one,
and it had p in the game the cast started from -/
theorem one_kept (g : Game) (ids : List Nat) (keep : Nat → Bool) (p : GO → Bool)
    (h : match ids with | [i] => (findBf g i).any p | _ => false) :
    (ids.filter keep).length ≤ 1 ∧ ∀ i ∈ ids.filter keep, ∃ o, findBf g i = some o ∧ p o = true := by
  match ids, h with
  | [i], h =>
    refine ⟨by simp only [List.filter]; split <;> simp, fun j hj => ?_⟩
    have hj := (List.mem_filter.mp hj).1; simp only [List.mem_singleton] at hj; subst hj
    cases hf : findBf g j with
    | none => simp [hf] at h
    | some o => exact ⟨o, rfl, by simpa [hf] using h⟩

/-- THEOREM (702.119b): emerge from [quality]: when the card data's sacrifice choice for the spell is one
creature with the quality the caster controls (oneWith), the cast sacrifices at most that creature,
and only a creature with the quality the caster controlled -/
theorem emerge_quality (R : Rules) (pl : Nat) (c c' : CS) (q : GO → Bool)
    (h : oneWith (fun o => o.p.isCreature && q o) c.ps.s.g pl (R.xsac c.ps.s.g c.ps.s.g.fresh) = true) :
    (xsList R pl c c').length ≤ 1 ∧ ∀ i ∈ xsList R pl c c', ∃ o, findBf c.ps.s.g i = some o ∧
      o.p.ctrl = pl ∧ o.p.isCreature = true ∧ q o = true := by
  have := one_kept c.ps.s.g (R.xsac c.ps.s.g c.ps.s.g.fresh) (fun i => (findBf c'.ps.s.g i).any (·.p.ctrl == pl))
    (fun o => o.p.ctrl == pl && (o.p.isCreature && q o)) (by unfold oneWith at h; split at h <;> simp_all)
  refine ⟨this.1, fun i hi => ?_⟩
  obtain ⟨o, ho, hp⟩ := this.2 i hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨o, ho, hp.1, hp.2.1, hp.2.2⟩

/-- THEOREM (702.166a): bargain: the optional additional cost sacrifices nothing (no choice) or exactly
one artifact, enchantment or token the caster controlled -/
theorem bargain_sac (R : Rules) (pl : Nat) (c c' : CS)
    (h : bargainOK c.ps.s.g pl (R.xsac c.ps.s.g c.ps.s.g.fresh) = true) :
    (xsList R pl c c').length ≤ 1 ∧ ∀ i ∈ xsList R pl c c', ∃ o, findBf c.ps.s.g i = some o ∧ o.p.ctrl = pl ∧
      (o.p.hasType SB.CT.artifact || o.p.hasType SB.CT.enchantment || CovW1b_K14.mergedPermanentIsToken c.ps.s.g o) = true := by
  unfold xsList
  cases hx : R.xsac c.ps.s.g c.ps.s.g.fresh with
  | nil => simp
  | cons i is =>
    rw [hx] at h
    have := one_kept c.ps.s.g (i :: is) (fun i => (findBf c'.ps.s.g i).any (·.p.ctrl == pl))
      (fun o => o.p.ctrl == pl && (o.p.hasType SB.CT.artifact || o.p.hasType SB.CT.enchantment || CovW1b_K14.mergedPermanentIsToken c.ps.s.g o))
      (by unfold bargainOK at h; split at h <;> simp_all)
    refine ⟨this.1, fun j hj => ?_⟩
    obtain ⟨o, ho, hp⟩ := this.2 j hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨o, ho, hp.1, hp.2⟩

/-- THEOREM (702.188a): web-slinging: with the card data's return choice a tapped creature the caster
controls (returnOK with "tapped"), the cast returns at most that one creature, and only a tapped
creature the caster controlled -/
theorem web_tapped (R : Rules) (pl : Nat) (c c' : CS)
    (h : returnOK c.ps.s.g pl (R.xret c.ps.s.g c.ps.s.g.fresh) (fun o => o.p.tapped) = true) :
    (xrList R pl c c').length ≤ 1 ∧ ∀ i ∈ xrList R pl c c', ∃ o, findBf c.ps.s.g i = some o ∧
      o.p.ctrl = pl ∧ o.p.isCreature = true ∧ o.p.tapped = true := by
  have := one_kept c.ps.s.g (R.xret c.ps.s.g c.ps.s.g.fresh) (fun i => (findBf c'.ps.s.g i).any (·.p.ctrl == pl))
    (fun o => o.p.ctrl == pl && o.p.isCreature && o.p.tapped) (by unfold returnOK at h; split at h <;> simp_all)
  refine ⟨this.1, fun i hi => ?_⟩
  obtain ⟨o, ho, hp⟩ := this.2 i hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨o, ho, hp.1.1, hp.1.2, hp.2⟩

end CR.CovSweep_Cost

namespace CR.CovSweep_Cost
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (601.4): the cast is announced with all its choices in one input, so a choice made "later"
(an additional or alternative cost) can make an option chosen "earlier" (a mode) available: when the
card's mode/cost coupling accepts the mode with the costs chosen in the same input, the cast's last
check does not refuse it for that mode (no split second, the card's own window open, a mana cost) -/
theorem later_choice_enables (R : Rules) (g : Game) (pos : TurnPos) (nm md : Nat) (alt : Option Nat) (adds : List Nat) (fr : Bool)
    (hm : R.mOK nm md alt adds = true) (hs : ssOn g = false) (hw : R.castWhen nm pos g = true) (hn : R.noMC nm = false) :
    castGate R g pos nm md alt adds fr = true := by
  simp [castGate, hm, hs, hw, hn]

/-- THEOREM (601.3a, 601.5): a prohibition whose application depends on choices of the proposal (card data
read by the cast's coupling gate on the chosen mode and costs): with choices that leave it prohibited, the
whole cast input is reversed (the loop state is unchanged); with choices that lift it, the gate lets the
same card be cast -/
theorem prohibition_by_choices (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds adds' dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hp : R.mOK o.p.name md alt adds = false) (hl : R.mOK o.p.name md alt adds' = true)
    (hs : ssOn s.cc.c.ps.s.g = false) (hw : R.castWhen o.p.name s.pos s.cc.c.ps.s.g = true) (hn : R.noMC o.p.name = false) (fr : Bool) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s ∧
    castGate R s.cc.c.ps.s.g s.pos o.p.name md alt adds' fr = true :=
  ⟨CovW2_K22.mode_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hp,
   later_choice_enables R _ _ _ _ _ _ fr hl hs hw hn⟩

end CR.CovSweep_Cost

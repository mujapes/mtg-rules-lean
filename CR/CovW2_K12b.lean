import CR.FaceDownCast
import CR.CovR95a
import CR.CovW2_K12
/-!
# W2 K12: morph and disguise as card data on the cast input and the face-up action

A card with morph or disguise gives the cast input its face-down profile (Rules.fdProf: the 2/2 face-down
characteristics; disguise also the keyword parameters of ward {2}, Rules.fdKps) and the face-up
procedure its cost (Rules.mayUp/upCost). The face-down cast costs {3} plus the additional costs chosen
(costFD), marks the spell face down with the profile (fdMark), and is impossible for a card without a
profile. Quantified over every rules record and state.
-/
namespace CR.CovW2_K12b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (702.37a): morph: the card may be cast as a 2/2 face-down creature by paying {3} rather than its
mana cost (with no additional cost chosen, exactly {3}), the spell being marked face down with the 2/2
profile; and the face-down permanent is turned face up by the morph procedure for its morph cost -/
theorem morph_def (R : Rules) (nm : Nat) (g : Game) (kw : Nat) (hp : R.fdProf nm = some ((2, 2), kw))
    (h : downOf g g.fresh = none) (mc : Game → Nat → Cost) (c : CS) (pl i : Nat) :
    costFD R nm [] nm = fdCost ∧ fdCost = { colored := {}, generic := 3 } ∧
    downOf (fdMark R nm g) g.fresh = some ((2, 2), kw) ∧ downNow (fdMark R nm g) g.fresh = true ∧
    upPay (CovW2_K12.manifestUp (fun _ _ => true) mc R) c pl i = payS c pl (mc c.ps.s.g i) :=
  ⟨FaceDownCast.costFD_plain R nm, rfl, (FaceDownCast.fdMark_down R nm g _ hp h).1, (FaceDownCast.fdMark_down R nm g _ hp h).2.1, rfl⟩

/-- THEOREM (702.168a, 702.168b): disguise: the card may be cast as a 2/2 face-down creature with ward {2}
(the profile's keyword parameters (ward bit, 2)) for {3}; the spell is marked face down with exactly
those characteristics -/
theorem disguise_def (R : Rules) (nm : Nat) (g : Game) (kw wardBit : Nat) (hp : R.fdProf nm = some ((2, 2), kw))
    (hk : R.fdKps nm = [(wardBit, 2)]) (h : downOf g g.fresh = none) :
    costFD R nm [] nm = fdCost ∧
    downOf (fdMark R nm g) g.fresh = some ((2, 2), kw) ∧ downNow (fdMark R nm g) g.fresh = true ∧
    downKwp (fdMark R nm g) g.fresh = [(wardBit, 2)] := by
  obtain ⟨a, b, c⟩ := FaceDownCast.fdMark_down R nm g _ hp h
  exact ⟨FaceDownCast.costFD_plain R nm, a, b, c.trans hk⟩

/-- THEOREM (702.168c): a card can't normally be cast face down; a disguise ability (a face-down profile in
the card data) allows it: without one the face-down cast does nothing -/
theorem disguise_needed (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hp : R.fdProf o.p.name = none) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv true) = s :=
  CovR95a.facedown_needs_morph R ctr cpy dest tgt legal X a s i md x tg alt adds dv o hd hf hp

end CR.CovW2_K12b

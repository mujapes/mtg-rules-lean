import CR.CastSacCost
import CR.GameValidAllP4

/-!
# 702.196 beam me up (R49, GAPS 340): the return part of the cost in the Rules.xret slot

702.196a: cast from the graveyard (an instant or sorcery) paying [cost] and returning a creature you
control to its owner's hand instead of the mana cost; exile it instead if it would leave the stack
(the R35 ext 11 mark, as flashback). 702.196b: a creature that can't be beamed up can't be returned
for it: the card data's `canBeam` is the extra test of returnOK.
-/

namespace CR.Gm
open CR.CastSacCost

/-- the beam me up return part: exactly one creature pl controls that can be beamed up -/
def beamOK (canBeam : GO → Bool) (g : Game) (pl : Nat) (ids : List Nat) : Bool := returnOK g pl ids canBeam

/-- THEOREM (702.196a): the return part is exactly one creature the caster controls -/
theorem beam_one (canBeam) (g : Game) (pl : Nat) (ids : List Nat) (h : beamOK canBeam g pl ids = true) :
    ∃ i o, ids = [i] ∧ findBf g i = some o ∧ o.p.ctrl = pl ∧ o.p.isCreature = true ∧ canBeam o = true := by
  unfold beamOK returnOK at h
  split at h
  · rename_i i
    cases hf : findBf g i with
    | none => simp [hf] at h
    | some o => simp [hf] at h; exact ⟨i, o, rfl, hf, h.1.1, h.1.2, h.2⟩
  · simp at h

/-- THEOREM (702.196b): a creature that can't be beamed up never pays the return part -/
theorem beam_cant (canBeam) (g : Game) (pl i : Nat) (o : GO) (hf : findBf g i = some o) (hc : canBeam o = false) :
    beamOK canBeam g pl [i] = false := by
  simp [beamOK, returnOK, hf, hc]


/-! ## R50: on the loop as card data (no hub edit): Rules.xret + Rules.gyc

A beam me up card's xret is `beamX` (the chosen return, read by `pick` from the game's inputs, kept
only if it is one creature that can be beamed up); its gyc row is (some alt, true): castable from the
graveyard for the beam cost and exiled instead when it leaves the stack (ext 11 via gyMark, read by exZ). -/

/-- card data for Rules.xret: the chosen ids if they are exactly one creature that can be beamed up -/
def beamX (canBeam : GO → Bool) (pick : Game → Nat → List Nat) (g : Game) (sp : Nat) : List Nat :=
  match pick g sp with
  | [i] => if (findBf g i).any (fun o => o.p.isCreature && canBeam o) then [i] else []
  | _ => []

/-- THEOREM (702.196a/b): the return part is nothing or exactly one creature that can be beamed up -/
theorem beamX_one (canBeam pick) (g : Game) (sp : Nat) :
    beamX canBeam pick g sp = [] ∨ ∃ i o, beamX canBeam pick g sp = [i] ∧ findBf g i = some o ∧
      o.p.isCreature = true ∧ canBeam o = true := by
  unfold beamX; split
  · rename_i i _
    split
    · rename_i h
      cases hf : findBf g i with
      | none => simp [hf] at h
      | some o => simp [hf] at h; exact Or.inr ⟨i, o, rfl, hf, h.1, h.2⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- THEOREM (702.196a on the loop): the cast returns at most one permanent, the caster's, and only a
creature that could be beamed up (xrList keeps only what the caster controls) -/
theorem beam_loop_one (R : GameValid.Rules) (canBeam pick) (hR : R.xret = beamX canBeam pick) (pl : Nat) (c c' : CS) :
    (GameValid.xrList R pl c c').length ≤ 1 := by
  unfold GameValid.xrList; rw [hR]
  rcases beamX_one canBeam pick c.ps.s.g c.ps.s.g.fresh with h | ⟨i, o, h, -⟩ <;> rw [h]
  · simp
  · simp only [List.filter]; split <;> simp

/-- THEOREM (702.196a "exile it instead"): cast through its graveyard permission, the cast marks the
new spell (id g.fresh) in ext 11, so exZ sends it to exile whatever zone it would go to -/
theorem beam_exiled (R : GameValid.Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat)
    (hg : R.gyc nm = some (alt, true)) (hu : GameValidAll.gyUse R g pl i = true)
    (automatic : GameValidAll.extraGraveCastChoice g pl i = none) (z : Zone) :
    GameValidAll.gxOf R g pl i nm alt = some (pl, i, true) ∧
    GameValidStack.exZ (GameValidAll.gyMark (some (pl, i, true)) g) g.fresh z = .exile := by
  refine ⟨by simp [GameValidAll.gxOf, GameValidAll.gyPermissionAtCost, automatic, hu, hg], ?_⟩
  simp [GameValidStack.exZ, GameValidAll.gyMark]

end CR.Gm

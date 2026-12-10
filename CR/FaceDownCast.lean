import CR.GameValidAllP5
import CR.FaceDownLoop
/-!
# 708.4 / 702.37c / 702.168c casting a spell face down, on the loop's castC (R27, GAPS 315)

The loop's cast input `FIn.castC i md x tg alt adds dv fd` has the flag `fd` (cast face down).
* 708.4/702.37c: only a card whose card data gives a face-down profile (`Rules.fdProf`: morph,
  megamorph, disguise) may be cast face down; it is the alternative way of casting (no other
  alternative cost, not a free cast: 118.9a), no X (107.3b): `fdChoiceOK`; otherwise nothing
  happens (fd_refused)
* 702.37c/702.168c: the cost is {3} (plus chosen additional costs, 601.2f): `costFD`
  (costFD_plain)
* 708.4: the spell (the new stack object, id = the object counter) is face down with the profile
  and its keyword parameters (disguise: ward {2}, Game.dkwp): `fdMark` (fdMark_down), so every
  layer function that reads Game.down (P/T, types, abilities, kwP6) sees the profile
* the mark is written only when the cast goes through (fdIn_not: no mark otherwise, so no later
  object can inherit it, as in GAPS 330b); a face-up cast is exactly the old cast (fdIn_up)
-/
namespace CR.FaceDownCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (708.4): asking to cast face down a card with no face-down profile changes nothing -/
theorem fd_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hp : R.fdProf o.p.name = none) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv true) = s := by
  have hp' : (ckR R o).fdProf o.p.name = none := hp
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, fdChoiceOK, hp', Option.isSome_none,
    Bool.false_and, Bool.not_true, Bool.false_or, Bool.and_false]

/-- THEOREM (702.37c/702.168c): with no additional costs, the face-down spell costs exactly {3} -/
theorem costFD_plain (R : Rules) (nm : Nat) : costFD R nm [] nm = fdCost := by
  simp [costFD]

/-- other cards keep their own costs -/
theorem costFD_other (R : Rules) (nm n : Nat) (adds : List Nat) (h : n ≠ nm) : costFD R nm adds n = R.cost n := by
  simp [costFD, h]

/-- THEOREM (708.4): the mark makes the next object (the spell) face down with the card's profile
and exactly the profile's keyword parameters -/
theorem fdMark_down (R : Rules) (nm : Nat) (g : Game) (prof : (Int × Int) × Nat) (hp : R.fdProf nm = some prof)
    (h : downOf g g.fresh = none) :
    downOf (fdMark R nm g) g.fresh = some prof ∧ downNow (fdMark R nm g) g.fresh = true ∧
    downKwp (fdMark R nm g) g.fresh = R.fdKps nm := by
  have hn : g.down.any (·.1 == g.fresh) = false := by
    simp only [downOf, Option.map_eq_none_iff, List.find?_eq_none] at h
    simpa using h
  simp [fdMark, hp, hn, downOf, downNow, downKwp]

/-- a face-up cast marks nothing face down (R30: the cast's other records, alternative cost and
mana spent, are written) -/
theorem fdIn_up (R : Rules) (ok : Bool) (nm : Nat) (c : CS) (alt : Option Nat) (sp : Nat) (ad : List Nat) :
    (fdIn R false ok nm c alt sp ad).ps.s.g.down = c.ps.s.g.down := by
  unfold fdIn; split
  · show (castMark R false alt nm c.ps.s.g sp ad).down = _; unfold castMark spMark adMark; cases alt <;> rfl
  · rfl

/-- a cast that does not go through leaves no face-down mark -/
theorem fdIn_not (R : Rules) (fd : Bool) (nm : Nat) (c : CS) : fdIn R fd false nm c = c := by
  simp [fdIn]

end CR.FaceDownCast

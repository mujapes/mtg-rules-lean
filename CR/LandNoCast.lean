import CR.GameValidAllP5
/-!
# 305.9 a land card is never cast as a spell, on both cast paths of the loop (R20, GAPS 310)

R20 hub edit: `Move.apply (.cast pl i)` (the core cast move, also what castC hands to fcAct) does
nothing when the object it would cast is a land card (`landCast`, by card name via `Rules.isLand`),
and `choiceOK` (the castC announcement check) refuses a land card name as its first conjunct.
Lands are played only through the special action of 305.1 (FIn.land, GameValidAllP3).
-/
namespace CR.LandNoCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- landCast is exactly "the object the move would cast is a land card" -/
theorem landCast_iff (R : Rules) (c : CS) (pl i : Nat) :
    landCast R c pl i = true ↔ ∃ o, findCast c.ps.s.g pl i = some o ∧ R.isLand o.p.name = true := by
  unfold landCast; cases findCast c.ps.s.g pl i <;> simp

/-- 305.9: the core cast move on a land card changes nothing -/
theorem cast_land_refused (R : Rules) (c : CS) (pl i : Nat) (o : GO)
    (hf : findCast c.ps.s.g pl i = some o) (hl : R.isLand o.p.name = true) :
    (Move.cast pl i).apply R c = c := by
  rw [Move.apply_cast, if_pos (by simp [(landCast_iff R c pl i).2 ⟨o, hf, hl⟩])]

/-- on a nonland card the move is the core cast (601.2), then the sacrifice cost part (R33) -/
theorem cast_nonland (R : Rules) (c : CS) (pl i : Nat)
    (seated : pl < R.table.n) (h : ∀ o, findCast c.ps.s.g pl i = some o → R.isLand o.p.name = false)
    (hb : legCastBad c pl i = false) :
    (Move.cast pl i).apply R c = xsCast R pl c (Gm.cast R.cost R.sorc R.main c pl i) := by
  rw [Move.apply_cast, if_neg]
  intro hl; simp [hb, Nat.not_le_of_gt seated] at hl
  obtain ⟨o, hf, hl⟩ := (landCast_iff R c pl i).1 hl; rw [h o hf] at hl; cases hl

/-- 305.9: a legal castC announcement never names a land card -/
theorem choice_not_land (R : Rules) (g : Game) (legal) (src nm md x : Nat) (tg : List Tgt)
    (h : choiceOK R g legal src nm md x tg = true) : R.isLand nm = false := by
  simp only [choiceOK, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.1.1.1.1

/-- 305.9 in the loop: announcing a land card as a spell changes nothing -/
theorem castC_land_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hl : R.isLand o.p.name = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s := by
  apply castC_illegal R ctr cpy dest tgt legal X a s i md x tg o hd hf
  cases hc : choiceOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg
  · rfl
  · have h2 : R.isLand o.p.name = false := choice_not_land (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) _ legal _ _ _ _ tg hc
    rw [h2] at hl; cases hl

end CR.LandNoCast

import CR.KwR100a
import CR.GameValidAllP6
set_option linter.deprecated false
/-!
# R100: what a cast through the cast input remembers (kicker family, 702.33d-f)

`castC` (GameValidAllP4) is the loop's cast transition with the caster's cost choice (alt, adds);
since R100 it reads the object's cost keywords through `ckR` (one record per cost kind,
`ckTable`). General theorem `cast_records`: a cast that goes through records the chosen
additional costs with the new spell (FC.kicks), and the choice was legal for the card and its
keywords; a cast that does not go through records nothing.
-/
namespace CR.KwR100b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem cast_records (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks = s.kicks ∨
    ((fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks = (s.cc.c.ps.s.g.fresh, adds) :: s.kicks ∧
      costChoiceOK (ckR R o) o.p.name alt adds = true) := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split
    · split
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hc.1.1.1.1.1.1.1.2⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- THEOREM (702.33d): a spell is "kicked" exactly as its controller declared paying its kicker
costs: after a cast through the cast input that went through (it recorded anything), the new
spell's record is the list of chosen additional costs, each one the card or its keywords offers -/
theorem kicked_declared (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks) :
    (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks.lookup s.cc.c.ps.s.g.fresh = some adds ∧
    ∀ j ∈ adds, j < ((ckR R o).adds o.p.name).length := by
  rcases cast_records R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf with h | ⟨h, hc⟩
  · exact absurd h hne
  · refine ⟨by simp [h], fun j hj => ?_⟩
    simp only [costChoiceOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2 j hj

/-- THEOREM (702.33f): each kicker cost is recorded separately: for the new spell, cost j counts
as paid exactly when j was chosen, independently of every other cost -/
theorem kicked_each (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks) (j : Nat) :
    (((fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks.lookup s.cc.c.ps.s.g.fresh).getD []).contains j
      = adds.contains j := by
  rw [(kicked_declared R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne).1]; rfl

/-- THEOREM (702.33e): the abilities linked to kicker read only this spell's own record: the
resolving spell's effect (effChosen, its chosen mode/X recorded) is built from exactly the
additional costs chosen for it -/
theorem kicked_linked (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks)
    (chs) (c : Nat × Nat × List Tgt) (hch : chs.lookup s.cc.c.ps.s.g.fresh = some c) :
    effChosen R chs (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks (s.cc.c.ps.s.g.fresh, 0)
      = R.effMX (s.cc.c.ps.s.g.fresh, 0) c.1 c.2.1 adds := by
  rw [effChosen_chosen R chs _ _ c hch, (kicked_declared R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne).1]
  rfl

end CR.KwR100b

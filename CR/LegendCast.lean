import CR.GameValidAllP5
/-!
# 205.4e: the legendary instant/sorcery casting restriction, on both cast paths of the loop (R21)

R21 hub edit: `legCastBad c pl i` (GameValidP3) = the object pl would cast is a legendary instant
or sorcery (Perm.legend and the instant/sorcery card type, `nonperm`) and pl controls no legendary
creature or legendary planeswalker on the battlefield (phased-out permanents don't count, 702.26b).
`Move.apply (.cast ..)` refuses it next to 305.9, and the castC announcement check refuses it as
its last conjunct (so the castC bookkeeping never records a refused cast).
-/
namespace CR.LegendCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- pl controls a legendary creature or planeswalker that is not phased out -/
def hasLegend (g : Game) (pl : Nat) : Bool :=
  g.objs.any fun x => onBf x && !(g.out.any (·.1 == x.p.id)) && x.p.ctrl == pl && x.p.isLegendary && (x.p.isCreature || x.p.pw)

theorem legCastBad_iff (c : CS) (pl i : Nat) :
    legCastBad c pl i = true ↔
      (∃ o, findCast c.ps.s.g pl i = some o ∧ o.p.legend = true ∧ o.p.nonperm = true) ∧ hasLegend c.ps.s.g pl = false := by
  unfold legCastBad hasLegend
  cases findCast c.ps.s.g pl i <;> simp

/-- 205.4e: a nonlegendary spell, or any permanent spell, is never restricted -/
theorem not_bad_of (c : CS) (pl i : Nat)
    (h : ∀ o, findCast c.ps.s.g pl i = some o → o.p.legend = false ∨ o.p.nonperm = false) :
    legCastBad c pl i = false := by
  cases hb : legCastBad c pl i
  · rfl
  · obtain ⟨⟨o, hf, hl, hn⟩, _⟩ := (legCastBad_iff c pl i).1 hb
    rcases h o hf with e | e <;> simp_all

/-- 205.4e: controlling a legendary creature or planeswalker lifts the restriction -/
theorem not_bad_with_legend (c : CS) (pl i : Nat) (h : hasLegend c.ps.s.g pl = true) :
    legCastBad c pl i = false := by
  cases hb : legCastBad c pl i
  · rfl
  · rw [((legCastBad_iff c pl i).1 hb).2] at h; cases h

/-- 205.4e: the core cast move on a restricted legendary instant/sorcery changes nothing -/
theorem cast_refused (R : Rules) (c : CS) (pl i : Nat) (h : legCastBad c pl i = true) :
    (Move.cast pl i).apply R c = c := by
  rw [Move.apply_cast, if_pos (by rw [h, Bool.or_true])]

/-- 205.4e in the loop: announcing a restricted legendary instant/sorcery changes nothing -/
theorem castC_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hb : legCastBad s.cc.c (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, hb, Bool.not_true, Bool.and_false, Bool.false_and]

end CR.LegendCast

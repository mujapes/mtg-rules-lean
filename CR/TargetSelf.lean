import CR.GameValidAllP5
/-!
# 115.5 a spell is an illegal target for itself, in the loop's casting (R18)

R18 hub edit (GameValidAllP3.choiceOK): the castC announcement is refused when a chosen target is the
spell itself, i.e. the object id the spell will have on the stack (the game's fresh counter at the
moment of casting: GameCast.cast / toStack give the spell id g.fresh, and FC.chs is keyed by it).
Before, nothing stopped a card-level `legal` predicate from accepting `.obj g.fresh`, and at
resolution the target recheck (effT/legalG) would have found the spell itself on the stack.
Abilities on the stack are not game objects (they are keys of WG.stack, not members of Game.objs),
so an ability can never be chosen as its own target: 115.5 holds for them by construction.
-/
namespace CR.TargetSelf
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 115.5: a legal announcement never targets the spell being cast -/
theorem choice_not_self (R : Rules) (g : Game) (legal) (src nm md x : Nat) (tg : List Tgt)
    (h : choiceOK R g legal src nm md x tg = true) : Tgt.obj g.fresh ∉ tg := by
  simp only [choiceOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm; have := h.1.2; simp [List.contains_iff_mem, hm] at this

/-- 115.5 in the loop: an announcement naming the spell itself as a target changes nothing -/
theorem castC_self_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hs : Tgt.obj s.cc.c.ps.s.g.fresh ∈ tg) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s := by
  apply castC_illegal R ctr cpy dest tgt legal X a s i md x tg o hd hf
  cases hc : choiceOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg
  · rfl
  · exact absurd hs (choice_not_self (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) _ legal _ _ _ _ tg hc)

end CR.TargetSelf

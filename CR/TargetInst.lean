import CR.TargetSelf
/-!
# 115.3 "the same object or player can't be chosen more than once for each instance of the word
'target'" on the loop's cast (R19)

R19 hub edit: `Rules.tinst nm md` lists, per card and mode, the sizes of the consecutive groups of
the target list, one group per instance of the word "target"; `choiceOK` (the castC check)
requires `tgroupsOK`: no object or player twice inside one group. Targets past the listed groups
are unconstrained, and the default (no groups) is the pre-R19 behaviour.

* 115.3  a duplicate inside one instance refuses the whole announcement (dup_refused,
         castC_dup_refused: the loop's state is unchanged)
* 115.3  the same object may be chosen once for each instance: duplicates across groups are fine
         (across_ok, replicate_ok)
* one instance covering all targets = all targets distinct (single_iff)
* default rules: no constraint (default_ok)
-/
namespace CR.TargetInst
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem nil_ok (tg : List Tgt) : tgroupsOK [] tg = true := rfl

/-- a card with no grouping declared is checked as before R19 -/
theorem default_ok (R : Rules) (tg : List Tgt) (nm md : Nat) (h : R.tinst nm md = []) :
    tgroupsOK (R.tinst nm md) tg = true := by rw [h]; rfl

/-- one instance covering the whole list: every target distinct -/
theorem single_iff (tg : List Tgt) : tgroupsOK [tg.length] tg = true ↔ tg.Nodup := by
  simp [tgroupsOK]

/-- the later groups are checked on what follows the first group -/
theorem tail_ok (k : Nat) (ks : List Nat) (tg : List Tgt) (h : tgroupsOK (k :: ks) tg = true) :
    tgroupsOK ks (tg.drop k) = true := by
  simp only [tgroupsOK, Bool.and_eq_true] at h; exact h.2

/-- the first group is duplicate-free -/
theorem head_nodup (k : Nat) (ks : List Nat) (tg : List Tgt) (h : tgroupsOK (k :: ks) tg = true) :
    (tg.take k).Nodup := by
  simp only [tgroupsOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- 115.3: a duplicate inside one instance fails the check -/
theorem dup_refused (k : Nat) (ks : List Nat) (tg : List Tgt) (h : ¬ (tg.take k).Nodup) :
    tgroupsOK (k :: ks) tg = false := by
  simp [tgroupsOK, h]

/-- 115.3: the same object or player once per instance is fine: two one-target instances may name
the same thing -/
theorem across_ok (t : Tgt) : tgroupsOK [1, 1] [t, t] = true := by
  simp [tgroupsOK]

/-- any number of one-target instances all naming t -/
theorem replicate_ok (t : Tgt) : ∀ n, tgroupsOK (List.replicate n 1) (List.replicate n t) = true
  | 0 => rfl
  | n + 1 => by
    simp [List.replicate_succ, tgroupsOK, replicate_ok t n]

/-- the castC check includes 115.3 -/
theorem choice_groups (R : Rules) (g : Game) (legal) (src nm md x : Nat) (tg : List Tgt)
    (h : choiceOK R g legal src nm md x tg = true) : tgroupsOK (R.tinst nm md) tg = true := by
  simp only [choiceOK, Bool.and_eq_true] at h; exact h.2

/-- 115.3 in the loop: an announcement naming one object or player twice for one instance of
"target" changes nothing -/
theorem castC_dup_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hg : tgroupsOK (R.tinst o.p.name md) tg = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s := by
  apply castC_illegal R ctr cpy dest tgt legal X a s i md x tg o hd hf
  cases hc : choiceOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg
  · rfl
  · have h2 : tgroupsOK (R.tinst o.p.name md) tg = true := choice_groups (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) _ legal _ _ _ _ tg hc
    rw [h2] at hg; cases hg

end CR.TargetInst

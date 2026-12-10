import CR.TargetInst
/-!
# 115.3 for activated abilities in the loop (R20, rest of GAPS 308 for 602.2b)

R20 hub edit: Rules.atinst nm k (instance sizes of the word "target" in activated ability k of card
nm) and GameValidAllP4.actGrpBad in the .m input's refusal test: an activation whose chosen targets
name the same object or player twice within one instance is refused, exactly like a cast
announcement (TargetInst, R19). Same object once per instance stays allowed (TargetInst.across_ok).
Triggered abilities (603.3d, FIn.order tc) are still ungrouped: GAPS 308.
-/
namespace CR.ActTargetInst
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- actGrpBad reads exactly the source's groups -/
theorem grpBad_iff (R : Rules) (g : Game) (ts) (pl src k : Nat) (cs : List Nat) (o : GO) (hf : findBf g src = some o) :
    actGrpBad R g ts (.act pl src k cs) = !tgroupsOK (R.atinst o.p.name k) (ts (src, 2 * k + 1)) := by
  simp [actGrpBad, hf]

/-- with no groups listed for the ability (default), nothing changes from before R20 -/
theorem grpBad_default (g : Game) (ts) (mv : Move) (R : Rules) (h : ∀ nm k, R.atinst nm k = []) :
    actGrpBad R g ts mv = false := by
  cases mv <;> simp only [actGrpBad]
  split <;> simp [h, tgroupsOK]

/-- 115.3 in the loop: an activation naming one object or player twice for one instance of
"target" changes nothing -/
theorem act_dup_refused (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (tg : Option (List Tgt)) (hd : s.cc.c.ps.stepDone = false) (o : GO)
    (hf : findBf s.cc.c.ps.s.g src = some o)
    (hg : tgroupsOK (R.atinst o.p.name k) (actTg (tgtC s tgt) tg (src, 2 * k + 1)) = false) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s := by
  have : actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) (.act pl src k cs) = true := by
    rw [grpBad_iff R _ _ pl src k cs o hf, hg]; rfl
  simp [fcstep, hd, this]

/-- a one-instance ability: two equal targets in that instance are refused -/
theorem act_single_dup (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (hd : s.cc.c.ps.stepDone = false) (o : GO) (hf : findBf s.cc.c.ps.s.g src = some o) (t : Tgt)
    (hi : R.atinst o.p.name k = [2]) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) (some [t, t])) = s :=
  act_dup_refused R ctr cpy dest tgt legal X a s pl src k cs _ hd o hf (by simp [hi, actTg, tgroupsOK])

end CR.ActTargetInst

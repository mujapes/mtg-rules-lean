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

/-- The activation checks the source ability’s target count and groups. -/
theorem grpBad_iff (R : Rules) (g : Game) (ts) (pl src k : Nat) (cs : List Nat) (o : GO) (hf : findBf g src = some o) :
    actGrpBad R g ts (.act pl src k cs) =
      (!actTargetCountOK R o.p.name k (ts (src, 2 * k + 1)).length ||
       !tgroupsOK (R.atinst o.p.name k) (ts (src, 2 * k + 1))) := by
  simp [actGrpBad, hf]

/-- with no groups listed for the ability (default), nothing changes from before R20 -/
theorem grpBad_default (g : Game) (ts) (mv : Move) (R : Rules) (h : ∀ nm k, R.atinst nm k = [])
    (hr : ∀ nm k, R.actTargetRange nm k = none) :
    actGrpBad R g ts mv = false := by
  cases mv <;> simp only [actGrpBad]
  split <;> simp [h, hr, tgroupsOK, actTargetCountOK]

/-- 115.3 in the loop: an activation naming one object or player twice for one instance of
"target" changes nothing -/
theorem act_dup_refused (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (tg : Option (List Tgt)) (hd : s.cc.c.ps.stepDone = false) (o : GO)
    (hf : findBf s.cc.c.ps.s.g src = some o)
    (hg : tgroupsOK (R.atinst o.p.name k) (actTg (tgtC s tgt) tg (src, 2 * k + 1)) = false) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s := by
  have : actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) (.act pl src k cs) = true := by
    simp [grpBad_iff R _ _ pl src k cs o hf, hg]
  simp [fcstep, hd, this]

/-- a one-instance ability: two equal targets in that instance are refused -/
theorem act_single_dup (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (hd : s.cc.c.ps.stepDone = false) (o : GO) (hf : findBf s.cc.c.ps.s.g src = some o) (t : Tgt)
    (hi : R.atinst o.p.name k = [2]) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) (some [t, t])) = s :=
  act_dup_refused R ctr cpy dest tgt legal X a s pl src k cs _ hd o hf (by simp [hi, actTg, tgroupsOK])

/-- 115.6: choosing zero targets passes the activation target gate when
the ability's range permits it, even if the ability has target groups. -/
theorem act_zero_targets (R : Rules) (g : Game) (pl src k maximum : Nat) (cs : List Nat)
    (o : GO) (hf : (findBf g src).orElse (fun _ => findHG g pl src) = some o) (hr : R.actTargetRange o.p.name k = some (0, maximum)) :
    actGrpBad R g (fun _ => []) (.act pl src k cs) = false := by
  simp only [actGrpBad, hf]
  simp [actTargetCountOK, hr]
  generalize R.atinst o.p.name k = groups
  induction groups with
  | nil => rfl
  | cons _ more ih => simpa [tgroupsOK] using ih

theorem act_count_refused (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat)
    (cs : List Nat) (tg : List Tgt) (hd : s.cc.c.ps.stepDone = false) (o : GO)
    (hf : findBf s.cc.c.ps.s.g src = some o)
    (hc : actTargetCountOK R o.p.name k tg.length = false) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) (some tg)) = s := by
  have hbad : actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) (some tg)) (.act pl src k cs) = true := by
    simp [actGrpBad, actTg, hf, hc]
  simp [fcstep, hd, hbad]

theorem activation_rejects_wrong_opponent_targets (R ctr cpy dest tgt legal X a)
    (s : FC) (player source slot : Nat) (costObjects : List Nat) (targets : Option (List Tgt))
    (priority : s.cc.c.ps.stepDone = false)
    (wrong : actOpponentChoiceBad s (actTg (tgtC s tgt) targets) (.act player source slot costObjects) = true) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act player source slot costObjects) targets) = s := by
  simp [fcstep, priority, wrong]

theorem activation_uses_selected_opponent_targets :
    let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let source : SB.Perm :=
      { id := 0, ctrl := 0, name := 9, tough := 2, damage := 0, dt := false, legend := false }
    let game : Game := { objs := [{ zone := .battlefield, p := source }], pls := [player, player, player], fresh := 1 }
    let marked := markActivationOpponentTargets game 9 0
    let pending := chooseActivationOpponent marked 5 0 0 0 2
    let wrongPlayer := submitActivationOpponentTargets pending 5 0 0 0 1 [.pl 1]
    let selected := submitActivationOpponentTargets pending 5 0 0 0 2 [.pl 1]
    let changedOpponent := chooseActivationOpponent selected 5 0 0 0 1
    activationOpponentTargetsOK wrongPlayer 5 0 0 9 0 [.pl 1] = false ∧
      activationOpponentTargetsOK selected 5 0 0 9 0 [.pl 1] = true ∧
      activationOpponentTargetsOK selected 5 0 0 9 0 [.pl 2] = false ∧
      activationOpponentTargetsOK changedOpponent 5 0 0 9 0 [.pl 1] = false ∧
      activationOpponentTargetsOK selected 6 0 0 9 0 [.pl 1] = false := by
  decide

end CR.ActTargetInst

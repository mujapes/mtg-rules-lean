import CR.GameValidAllP5
import CR.CleanupM
/-!
# Sweep: loop-level rows that needed only a statement (402.2, 506.4a)

* 402.2: the maximum hand size is enforced only in the cleanup step: the discard input discards only
  while the active player is over the maximum (nothing at or under it), and while over it no input
  moves the turn on.
* 506.4a: the combat pruning of the loop (GameValidStack.prune, run after every move) keeps every
  declared attacker and blocker that is still a creature on the battlefield: no restriction is read,
  so effects that would have kept it from attacking or blocking don't remove it from combat.
-/
namespace CR.CovSweep_Loop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- discarding stops once the player is not over the maximum: at or under it, the discard input
removes nothing -/
theorem discardTo_not_over (R : Rules) (pl : Nat) : ∀ (ids : List Nat) (g : Game),
    overMax R g pl = false → discardTo R pl ids g = g
  | [], _, _ => rfl
  | i :: is, g, h => by
    unfold discardTo; simp only [List.foldl_cons, h, Bool.false_eq_true, ite_false]
    exact discardTo_not_over R pl is g h

/-- THEOREM (402.2): a player may hold any number of cards; only in the cleanup step must the active
player discard the excess: (a) at or under the maximum hand size the cleanup discard input discards
nothing; (b) while over it, the cleanup step can't end (no input changes the turn position) -/
theorem max_hand_cleanup (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (pl : Nat) (ids : List Nat) (g : Game)
    (hg : overMax R g pl = false) (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = true) :
    discardTo R pl ids g = g ∧ (fcstep R ctr cpy dest tgt legal X a s i).pos = s.pos :=
  ⟨discardTo_not_over R pl ids g hg, cleanup_holds R ctr cpy dest tgt legal X a s i hd hh⟩

/-- THEOREM (506.4a): after the loop's combat pruning, every attacker that is still a creature on the
battlefield is still attacking, and every block whose blocker and attacker both still are is still a
block, whatever restrictions now apply (prune reads none) -/
theorem declared_stay (s : CC) :
    (∀ x ∈ s.atk, onBfId s.c.ps.s.g x = true → x ∈ (prune s).atk) ∧
    (∀ b ∈ s.blk, onBfId s.c.ps.s.g b.1 = true → onBfId s.c.ps.s.g b.2 = true → b.2 ∈ s.atk → b ∈ (prune s).blk) := by
  refine ⟨fun x hx ho => List.mem_filter.mpr ⟨hx, ho⟩, fun b hb h1 h2 ha => ?_⟩
  refine List.mem_filter.mpr ⟨hb, ?_⟩
  simp only [h1, Bool.true_and, List.contains_iff_mem]
  exact List.mem_filter.mpr ⟨ha, h2⟩

end CR.CovSweep_Loop

namespace CR.CovSweep_Loop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (117.1b): the loop's activation check does not look at the step: for an ability with no
timing window of its own (Rules.actWhen always true, the default), the same activation is blocked or
allowed alike at every turn position -/
theorem act_any_step (R : Rules) (s : FC) (p : TurnPos) (mv : Move)
    (hw : ∀ o k pos g, R.actWhen o k pos g = true) :
    actBlocked R { s with pos := p } mv = actBlocked R s mv := by
  cases mv <;> simp only [actBlocked, hw, Bool.not_true] <;> rfl

end CR.CovSweep_Loop

namespace CR.CovSweep_Loop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (116.2d): a special action that lets a player ignore a static ability's effect for a duration
(a generic special action Rules.sa k whose run writes the record the static ability reads) is taken any
time that player holds priority and its own condition holds: the record is written and the loop goes on
with its 117.5 check; by a player without priority it does nothing -/
theorem ignore_sa (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hse : (R.sa k).se = false) (hfee : (R.sa k).fee s.pos s.cc.c.ps.s.g pl = none)
    (hlife : (R.sa k).lifeFee s.pos s.cc.c.ps.s.g pl = 0) :
    (pl = s.cc.c.ps.holder → (R.sa k).ok s.pos s.cc.c.ps.s.g pl = true →
      fcstep R ctr cpy dest tgt legal X a s (.sa pl k) =
        { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc
                         { s.cc with c := specialActionApply (R.sa k) s.pos s.cc.c pl } }) ∧
    (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl = false → fcstep R ctr cpy dest tgt legal X a s (.sa pl k) = s) := by
  constructor
  · intro hp ho; subst hp; simp [fcstep, hd, specialActionReady, ho, hse, hfee, hlife]
  · intro hp; simp [fcstep, hd, specialActionReady, hp]

end CR.CovSweep_Loop

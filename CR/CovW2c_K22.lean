import CR.CovW2_K22b
/-!
# W2c K22: what the exiling special actions leave (saK): foretell face down, suspend without a permission

W2c hub pass (GameValidAllP4.saK): after the exiling special action (R31 saG: the hand card exiled as
a new object, id g.fresh, with a lasting cast permission), timing kind 3 (foretell) records the exiled
card face down (Game.dpile, pile key (turn tag, 143)) and lets its owner look at it (Game.dlook); kind 2
(suspend) leaves no cast permission behind. Quantified over every rules record and loop state.
-/
namespace CR.CovW2c_K22
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (116.2h, 702.143a): foretelling is a special action its owner takes during their own turn with
priority: paying its cost (card data: {2}) the hand card is exiled face down, and its owner (only) may
look at it; on another player's turn nothing happens -/
theorem foretell (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool))
    (hd : s.cc.c.ps.stepDone = false) (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hk : R.exSAk oa.1.p.name k = 3) :
    (seatAllowed s.cc.c.ps.s.g s.pos.active pl = false → fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s) ∧
    (pl = s.cc.c.ps.holder → pl = s.pos.active → (payS s.cc.c pl oa.2.1).isSome = true →
      ReplGame.moveOK s.cc.c.ps.s.g i (saOrigin s.cc.c.ps.s.g i) .exile = true →
      fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) =
        { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (saK 3 oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } }) ∧
    (saK 3 oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)).dpile.head? = some (s.cc.c.ps.s.g.fresh, s.cc.c.ps.s.g.cleanups, 143) ∧
    (saK 3 oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)).dlook.head? = some (oa.1.owner, s.cc.c.ps.s.g.fresh) := by
  refine ⟨fun ha => CovW2_K22b.sa_refused R ctr cpy dest tgt legal X a s pl i k oa hd hf (by simp [saTime, hk, ha]),
    fun hh ha hp hmv => ?_, rfl, rfl⟩
  have e := CovW2_K22b.sa_accepted R ctr cpy dest tgt legal X a s pl i k oa hd hf hh (by simp [saTime, hk, ha]) hp hmv
  rw [hk] at e; exact e

/-- THEOREM (702.62a, 116.2f): the suspend special action exiles the card without leaving any permission to
cast it from exile (it is cast by its own trigger, not by its owner at will): the permissions after the
action are exactly those before it -/
theorem suspend_no_permission (owner : Nat) (g : Game) (i : Nat) (a : Cost × Cost × Bool) :
    (saK 2 owner g (saG g i owner a)).lcast = g.lcast ∧ (saK 2 owner g (saG g i owner a)).lcastT = g.lcastT := ⟨rfl, rfl⟩

end CR.CovW2c_K22

import CR.FaceUpLoop
/-!
# 702.37e / 702.168d / 116.2b: the turn-face-up cost is paid by the loop (R23, GAPS 315c)

R23 hub edit: `Rules.upCost g i` is the cost of face-down permanent i's own turn-face-up procedure
(its morph or disguise cost, 702.37e/702.168d; {0} for a manifested or cloaked creature card,
701.40b/701.58b). `FIn.up pl i` is accepted only if that cost can be paid from pl's mana pool
(`upPay`), and the special action pays it (`upPaid`). `Rules.mayUp` now only says the procedure
exists (card data: it has morph/disguise, or is a manifested creature card).

* 702.37e  an unpayable cost: nothing happens (up_unpaid)
* 601.2h-style payment: the pool loses exactly the cost (paid_total), other seats keep theirs
* 116.2b   paying needs no stack and leaves the game state as it was (paid_ps)
-/
namespace CR.UpCostLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 702.37e: a turn-face-up cost that can't be paid leaves the game unchanged -/
theorem up_unpaid (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hp : upPay R s.cc.c pl i = none) : fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [FaceUpLoop.fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  simp [hp]

/-- paying touches only the pools: board, stack and priority are as before (116.2b) -/
theorem paid_ps (R : Rules) (c : CS) (pl i : Nat) : (upPaid R c pl i).ps = c.ps := rfl

/-- 601.2h: the payer's pool after paying is what `pay` left -/
theorem paid_pool (R : Rules) (c : CS) (pl i : Nat) (p' : Mana) (hp : upPay R c pl i = some p')
    (hl : pl < c.pools.length) : (upPaid R c pl i).pools.getD pl {} = p' := by
  simp [upPaid, hp, List.getD, List.getElem?_set, hl]

/-- the pool loses exactly the turn-face-up cost -/
theorem paid_total (R : Rules) (c : CS) (pl i : Nat) (p' : Mana) (hp : upPay R c pl i = some p')
    (hl : pl < c.pools.length) :
    ((upPaid R c pl i).pools.getD pl {}).total + (R.upCost c.ps.s.g i).allMana.colored.total + ((R.upCost c.ps.s.g i).allMana.generic + (R.upCost c.ps.s.g i).allMana.snowS)
      = (c.pools.getD pl {}).total := by
  rw [paid_pool R c pl i p' hp hl]; exact pay_conserves _ _ _ (CR.Gm.payS_pay hp)

/-- other players' pools are untouched -/
theorem paid_other (R : Rules) (c : CS) (pl i q : Nat) (hq : q ≠ pl) :
    (upPaid R c pl i).pools.getD q {} = c.pools.getD q {} := by
  simp [upPaid, List.getD, List.getElem?_set, Ne.symm hq]

/-- the accepted action: the permanent is face up and the cost is paid -/
theorem up_accepted (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hh : pl = s.cc.c.ps.holder) (hu : upOK R s.cc.c.ps.s.g pl i = true) (p' : Mana)
    (hp : upPay R s.cc.c pl i = some p') :
    fcstep R ctr cpy dest tgt legal X a s (.up pl i) =
      { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (upG s.cc.c.ps.s.g i (R.upChoice s.cc.c.ps.s.g i)) (upPaid R s.cc.c pl i) } } := by
  rw [FaceUpLoop.fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  subst hh; simp [hu, hp]

end CR.UpCostLoop

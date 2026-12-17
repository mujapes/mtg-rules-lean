import CR.OutsideRun
import CR.Cascade
import CR.FcastRunP1
import CR.FcastRunP2
set_option linter.deprecated false
-- part 3 of CR.FcastRun (lines 310-453 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.FcastRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.GameMain CR.SeatOK CR.OutsideRun
variable {P : Pm → Prop}

theorem tmove_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (m : TMove) (c : CS) : FR P c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => fr_by move_fr R hR m c
  | check k active => fr_by window_fr R.abil k active _
  | _ => fr_rfl

theorem payE_fc (pl : Nat) (e : EffI) (g : Game) (he : PayE pl e) : (e.run g).fcast = g.fcast := by
  induction he generalizing g with
  | mana => exact runPrims_fc _ _ _
  | life _ => exact runPrims_fc _ _ _
  | discard _ _ => exact first_fc _ _ _
  | discardEnter i mods =>
    let moved := (discardEffect pl i .battlefield).run g
    have unchanged : moved.fcast = g.fcast := first_fc _ _ _
    change ((if (if (findBf moved g.fresh).isSome then 1 else 0) = (1 : Nat)
      then ReplGame.entE mods g.fresh else .prims 0 []).run moved).fcast = g.fcast
    by_cases present : (findBf moved g.fresh).isSome = true
    · simp only [present, ite_true]
      rw [← unchanged]
      unfold ReplGame.entE ReplGame.entX
      simp only [EffI.run]
      repeat' first | exact runPrims_fc _ _ _ | split
    · simpa [present, EffI.run, runPrims] using unchanged
  | unprepare _ => rfl
  | discardReveal _ _ _ step => exact step g
  | sacrifice i rz =>
    rcases sacrifice_shape g i rz with e | ⟨z, _, _, e⟩ <;> rw [e] <;> first | rfl | exact moveBf_fc _ _ _
  | returnPermanent id zone =>
    simp only [EffI.run]
    split
    · rfl
    · exact moveBf_fc _ _ _
  | writeBack tr =>
    simp only [EffI.run, ReplGame.wbG]
    split <;> rfl
  | recordMadness => rfl
  | seq _ _ ha hb =>
    exact (hb _).trans (ha _)

theorem wardPay_fc (R : Rules) (c : CS) : (wardPay R c).ps.s.g.fcast = c.ps.s.g.fcast := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', _, _, hc, e⟩ <;> rw [e]
  · show g'.fcast = c.ps.s.g.fcast
    exact hc.pres (fun g => g.fcast = c.ps.s.g.fcast) (fun e g he hg => by rw [payE_fc pl e g he]; exact hg) rfl

theorem tmoveT_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    FR P c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : FR P c.ps.s (wardPay R c).ps.s := FR.same (wardPay_fc R c)
    exact (gpass_fr _ _ _ (fun x s => effT_fr _ dest tgt legal hR x s) (wardPay R c).ps).after hw
  · fr_by tmove_fr R hR _ c

theorem tplayT_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), FR P c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by fr_rfl
  | m :: ms, c => (tplayT_fr R hR ctr cpy dest tgt legal ms _).after (tmoveT_fr R hR ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    FR P s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show FR P s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_fr R hR ctr cpy dest tgt legal m s.c
    cases m <;> fr_by this
  | block dp B => fr_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> fr_rfl
  | band _ _ => fr_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    fr_by tmoveT_fr R hR ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap =>
    show FR P s.c.ps.s (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g })
    exact (window_fr _ _ _ _).after (drawC_fr X hX ap s.c.ps.s.g)
  | fight dp asg => simp only [CMove.apply0]; split <;> fr_rfl

/-- the face-down mark of a cast (R27) leaves the cast permissions alone -/
theorem fdIn_fcast (R : Rules) (fd ok : Bool) (nm : Nat) (c : CS) (alt : Option Nat := none) (sp : Nat := 0) (ad : List Nat := []) (gx : Option (Nat × Nat × Bool) := none) (asp : Option (Nat × Nat) := none) (ph : Nat × Nat := (0, 0)) : (fdIn R fd ok nm c alt sp ad gx asp ph).ps.s.g.fcast = c.ps.s.g.fcast := by
  unfold fdIn; split
  · let rules := assistCastRules R c asp
    show (phyG ph.1 ph.2 (xcMark rules nm (castMark rules fd alt nm c.ps.s.g sp ad gx))).fcast = _
    rw [show ∀ g, (phyG ph.1 ph.2 g).fcast = g.fcast from fun g => by unfold phyG; split <;> rfl]
    show (castMark rules fd alt nm c.ps.s.g sp ad gx).fcast = _
    have e0 : (if fd then fdMark rules nm c.ps.s.g else c.ps.s.g).fcast = c.ps.s.g.fcast := by
      split
      · unfold fdMark; split <;> (try split) <;> rfl
      · rfl
    have e : (gyMark gx (if fd then fdMark rules nm c.ps.s.g else c.ps.s.g)).fcast = c.ps.s.g.fcast := by
      cases gx with
      | none => exact e0
      | some p => exact e0
    unfold castMark spMark adMark; cases alt
    · exact e
    · exact e
  · rfl

/-- the combat loop keeps FR P (no delayed trigger returns) -/
theorem cplay_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), FR P s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by fr_rfl
  | m :: ms, s => (cplay_fr R hR X hX ctr cpy dest tgt legal ms _).after (cmove_fr R hR X hX ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_fr (R : Rules) (X : RCtx) (hX : DrawNG P X) (p : TurnPos) (s : WG) : FR P s (entW R X p s) := by
  let entered := entW0 R X p s
  let more := phEvs p s.g ++ entryFaceTurnEvents p s.g entered.g ++
    loreEvs p s.g ++ stepTbaEvents R X p s.g
  change FR P s (begT R.abil p entered R.tmore R.tonce more)
  refine (begT_fr _ _ _).after ?_
  show FR P s (entW0 R X p s)
  unfold entW0; split
  · apply (window_fr _ _ _ _).after
    apply drawStepC_preserves X p.active s.g (fun state => ∀ x ∈ state.fcast, x ∈ s.g.fcast ∨ P x)
    · exact fun x hx => Or.inl hx
    · intro state seat h x hx
      rcases drawC_fr X hX seat state x hx with hi | hp
      · exact h x hi
      · exact Or.inr hp
  · split
    · fr_rfl
    · apply FR.same
      show (tbaG R p (loreG p (enterPDN X p s.g))).fcast = s.g.fcast
      rw [show (tbaG R p (loreG p (enterPDN X p s.g))).fcast = (loreG p (enterPDN X p s.g)).fcast by unfold tbaG; split <;> rfl]
      rw [show (loreG p (enterPDN X p s.g)).fcast = (enterPDN X p s.g).fcast by unfold loreG; split <;> rfl]
      unfold enterPDN; split
      · unfold dnEnter
        split <;> simp only [untapPermanents, dnTf, phasePrepare_frame (·.fcast) (fun _ _ _ => rfl)] <;> rfl
      · show (enter p s.g).fcast = s.g.fcast; unfold enter; split <;> first | rfl | (simp only [drawG]; split <;> rfl)


theorem thenW_fr (R : Rules) (X : RCtx) (hX : DrawNG P X) (p : TurnPos) (src : Option Nat) (s : WG) : FR P s (thenW R X p src s) := by
  unfold thenW; split
  · fr_rfl
  · rename_i e he
    obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp he
    exact (window_fr _ _ _ _).after (run_fc e s.g (hX.2 _ _ _ hk))

theorem advStepX_fr (R : Rules) (X : RCtx) (hX : DrawNG P X) (a : Bool) (fs : FS) : FR P fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · fr_rfl
  · fr_by (entW_fr R X hX _ _).after (thenW_fr R X hX _ _ _)

theorem settleC_fr (R : Rules) (c : CS) : FR P c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · fr_rfl
  · fr_by window_fr R.abil _ _ _

theorem landC_fr (R : Rules) (c : CS) (pl i : Nat) : FR P c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · fr_rfl
  · rename_i o ho
    by_cases h1 : R.isLand o.p.name = true
    · by_cases h2 : landDest c.ps.s.g o.p.id o.zone = .battlefield
      · simp only [h1, h2, ne_eq, not_true_eq_false, ite_true, ite_false]; fr_rfl
      · simp only [h1, h2, ne_eq, not_false_eq_true, ite_true]
        intro x hx
        have hx' : x ∈ ((EffI.first (fun x => x.p.id == o.p.id && isZ o.zone (holderOf o) x)
          (landDest c.ps.s.g o.p.id o.zone)).run c.ps.s.g).fcast := hx
        rw [first_fc] at hx'
        exact .inl hx'
    · simp only [h1, Bool.false_eq_true, ite_false]; fr_rfl

private theorem fcCastAct_fr (R : Rules)
    (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal ap pl card required choice)
    (cc : CC) (start result : FC)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result.cc)
    (hR : ∀ y, NG P (R.eff y)) (prior : FR P start.cc.c.ps.s cc.c.ps.s) :
    FR P start.cc.c.ps.s result.cc.c.ps.s :=
  (fcCastAct_rel (FR P) FR.after R ctr cpy dest tgt legal X ap pl card required choice cc result.cc success
    (cmove_fr R hR X hX ctr cpy dest tgt legal) (trigC_fr _ _ _)
    (fun _ _ => FR.same rfl) (fun _ => FR.same rfl) (fun _ _ _ => FR.same rfl)
    (fun w _ h => FR.same (payE_fc _ _ w.g h))).after prior

theorem fcstep_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    FR P s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), (∀ y, NG P (R'.eff y)) → FR P s.cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s :=
    fun R' tg' m hR' => fcAct_rel (FR P) FR.after R' ctr cpy dest tg' legal X _ m s.cc (cmove_fr R' hR' X hX ctr cpy dest tg' legal) (trigC_fr _ _ _) (fun _ _ => FR.same rfl) (fun _ => FR.same rfl) (fun _ _ _ => FR.same rfl)
  have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), (∀ y, NG P (R'.eff y)) → FR P cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s :=
    fun R' tg' m cc hR' => fcAct_rel (FR P) FR.after R' ctr cpy dest tg' legal X _ m cc (cmove_fr R' hR' X hX ctr cpy dest tg' legal) (trigC_fr _ _ _) (fun _ _ => FR.same rfl) (fun _ => FR.same rfl) (fun _ _ _ => FR.same rfl)
  have hRC : ∀ y, NG P ((rulesC s R).eff y) := hL s
  unfold fcstep; dsimp only
  by_cases hd : s.cc.c.ps.stepDone = true
  · rw [if_pos hd]
    split
    · unfold discStep; split
      · rename_i ids
        dsimp only; split
        · exact FR.same (discTeamG_fc R s.pos.active ids s.cc.c.ps.s.g)
        · exact (cmove_fr R hR X hX ctr cpy dest tgt legal _ _).after
            (FR.same (discTeamG_fc R s.pos.active ids s.cc.c.ps.s.g))
      · fr_rfl
    · apply FR.after _ (advStepX_fr R _ (skipX_ng R s X hX) a (fsOf s))
      all_goals (try fr_by settleC_fr R _)
  · rw [if_neg hd]
    split
    · split
      · fr_rfl
      · rename_i mv tg _
        have hp : FR P s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s := by unfold preAct; split <;> fr_rfl
        exact (hg _ _ _ _ (fun y => hL s y)).after hp
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · rename_i i
      split
      · have moved := landC_fr (P := P) R s.cc.c (landActor R s i) i
        have collected := trigC_fr (P := P) R.abil R.tmore R.tonce s.cc.c.ps.s.g
          { s.cc with c := landC R s.cc.c (landActor R s i) i }
        exact (cmove_fr R hR X hX ctr cpy dest tgt legal _ _).after (collected.after moved)
      · fr_rfl
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · fr_rfl
    · fr_by cmove_fr R hR X hX ctr cpy dest tgt legal _ _
    · fr_by cmove_fr R hR X hX ctr cpy dest tgt legal _ _
    · split
      · fr_rfl
      · split
        · split
          · split
            · fr_rfl
            · rename_i _ success
              refine fcCastAct_fr _ X hX ctr cpy dest _ legal s.pos.active _ _ _ _ _ s _ success ?_ ?_
              · exact fun y => hL s y
              · exact FR.same (fdIn_fcast _ _ _ _ _ _ _ _ _ _ _)
          · fr_rfl
        · fr_rfl
    · fr_byL hcm _ _ _ ?_
    · split
      · refine (cmove_fr R hR X hX ctr cpy dest tgt legal _ _).after ?_
        exact (trigC_fr _ _ _ _ _).after (FR.same rfl)
      · fr_rfl
    · split
      · split
        · apply FR.mid (cmove_fr R hR X hX ctr cpy dest tgt legal _ _) rfl
          show (moveFirst _ _ _).fcast = _; exact moveFirst_fc _ _ _
        · fr_rfl
      · fr_rfl
    · rename_i pl key
      split
      · unfold fcRound
        have kept : (specialActionApply (R.sa key) s.pos s.cc.c pl).ps.s.g.fcast = s.cc.c.ps.s.g.fcast := by
          change (specialActionMove (R.sa key) s.pos s.cc.c pl).ps.s.g.fcast = s.cc.c.ps.s.g.fcast
          have base : (specialActionBase (R.sa key) s.pos s.cc.c pl).ps.s.g.fcast =
              s.cc.c.ps.s.g.fcast := (specialActionPayLife_dkeeps _ _ _).fcast
          unfold specialActionMove
          dsimp only
          split
          · exact (bringOut_fc _ _ _ _).trans base
          · split
            · exact base
            · rename_i id _
              exact (discardWithReplacement_fc _ pl id).trans base
        exact (cmove_fr R hR X hX ctr cpy dest tgt legal _ _).after ((trigC_fr _ _ _ _ _).after (FR.same kept))
      · fr_rfl

/-- whole games in the rules' turn order keep FR P -/
theorem fcrun_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), FR P s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by fr_rfl
  | i :: is, s => (fcrun_fr R hR hL X hX ctr cpy dest tgt legal a is _).after (fcstep_fr R hR hL X hX ctr cpy dest tgt legal a s i)

theorem gstep_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    FR P s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · fr_rfl
  · split
    · fr_by fcstep_fr R hR hL X hX ctr cpy dest tgt legal a s _
    · fr_by GameValidAll.fcstepF_relW (FR P) (fun _ => FR.same rfl) FR.after R ctr cpy dest tgt legal X a (fun s i => fcstep_fr R hR hL X hX ctr cpy dest tgt legal a s i) (fun _ _ _ => FR.same rfl) s i   -- R96

theorem grun_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), FR P s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by fr_rfl
  | i :: is, s => (grun_fr R hR hL X hX ctr cpy dest tgt legal a is _).after (gstep_fr R hR hL X hX ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_fr (pl : Nat) (s : WG) : FR P s (purge pl s) := by fr_rfl

end CR.FcastRun

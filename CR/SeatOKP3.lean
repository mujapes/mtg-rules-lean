import CR.GameLeaveAll
import CR.SeatOKP1
import CR.SeatOKP2
import CR.ReplSeat
set_option linter.deprecated false
-- part 3 of CR.SeatOK (lines 575-851 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.SeatOK
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-! ## the rules' own turn flow (FC): turn-based actions, land drops, 117.5 settling -/

theorem enter_seats {n : Nat} (p : TurnPos) (g : Game) (h : Seats n g) : Seats n (enter p g) := by
  unfold enter; split
  · intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold untapGO; split <;> (try split) <;> simp)) h x hx
  · exact drawG_seats _ _ h
  · intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold clearGO; split <;> simp)) h x hx
  · exact h

private theorem phStep_seats {n : Nat} (ap : Nat) (g : Game) (h : Seats n g) :
    Seats n (phStep ap g) := by
  intro o' ho
  obtain ⟨A, B, e⟩ := phStep_shape ap g
  rw [e] at ho
  obtain ⟨o, hm, rfl⟩ := List.mem_map.mp ho
  simpa [phF] using h o hm

private theorem untapPermanents_seats {n : Nat} (ap : Nat) (g : Game) (h : Seats n g) :
    Seats n (untapPermanents ap g) := by
  intro x hx
  exact map_seats _ _ (keepF _ (fun o => by
    unfold untapIn untapGO
    split <;> (try split) <;> (try split) <;> (try split) <;> simp)) h x hx

theorem enterP_seats {n : Nat} (p : TurnPos) (g : Game) (h : Seats n g) : Seats n (enterP p g) := by
  unfold enterP; split
  · exact untapPermanents_seats _ _ (phStep_seats _ _ h)
  · exact enter_seats p g h

/-- R37: the day/night transforms (dnTf) change no owner or controller -/
theorem dnTf_seats {n : Nat} (X : RCtx) (l : List Nat) (g : Game) (h : Seats n g) : Seats n (dnTf X l g) := by
  intro o ho
  unfold dnTf at ho
  exact map_seats _ _ (keepF _ (fun x => ⟨(dnObject_kept _ _ x).2.2.2.1, (dnObject_kept _ _ x).2.2.2.2⟩)) h o ho

theorem loreG_seats {n : Nat} (p : TurnPos) (g : Game) (h : Seats n g) : Seats n (loreG p g) := by
  unfold loreG; split
  · intro o ho
    obtain ⟨o0, h0, rfl⟩ := List.mem_map.mp ho
    split
    · exact h o0 h0
    · exact h o0 h0
  · exact h

theorem tbaG_seats {n : Nat} (R : Rules) (p : TurnPos) (g : Game) (h : Seats n g) : Seats n (tbaG R p g) := by
  unfold tbaG; split
  · intro o' ho; simp only [SAct.run] at ho; obtain ⟨o, hm, rfl⟩ := List.mem_map.mp ho
    rw [((R.tba).hh p.active g o).2.2.2.1, ((R.tba).hh p.active g o).2.2.2.2]; exact h o hm
  · exact h

theorem phasePrepare_seats {n : Nat} (returning : List (Nat × Bool)) (g : Game)
    (h : Seats n g) : Seats n (phasePrepare returning g) := by
  induction returning generalizing g with
  | nil => exact h
  | cons entry rest ih =>
    apply ih
    exact EffI.run_seats (.prepareCopy entry.1 _) g trivial h

theorem entW_seats {n : Nat} (R : Rules) (X : RCtx) (hX : RCtxOK n X) (p : TurnPos) (s : WG) (h : Seats n s.g) :
    Seats n (entW R X p s).g := by
  show Seats n (entW0 R X p s).g
  unfold entW0; split
  · apply window_seats R.abil
    exact drawStepC_preserves X p.active s.g (Seats n ·) h (fun state seat => drawC_seats X hX seat state)
  · split
    · exact h
    · refine tbaG_seats R p _ (loreG_seats p _ ?_)
      show Seats n (enterPDN X p s.g)
      unfold enterPDN; split
      · rename_i isUntap
        apply untapPermanents_seats
        simp only [dnEnter, isUntap, ite_true]
        exact dnTf_seats X _ _ (phasePrepare_seats _ _ (phStep_seats _ _ h))
      · exact enter_seats p s.g h


theorem thenW_seats {n : Nat} (R : Rules) (X : RCtx) (hX : RCtxOK n X) (p : TurnPos) (src : Option Nat) (s : WG) (h : Seats n s.g) :
    Seats n (thenW R X p src s).g := by
  unfold thenW; split
  · exact h
  · rename_i e he
    obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp he
    exact window_seats R.abil _ _ _ (EffI.run_seats e s.g (hX.2 _ _ _ hk) h)

theorem advStepX_seats {n : Nat} (R : Rules) (X : RCtx) (hX : RCtxOK n X) (a : Bool) (fs : FS) (h : Seats n fs.ps.s.g) :
    Seats n (advStepX R X a fs).ps.s.g := by
  unfold advStepX; dsimp only
  by_cases hk : skipsAt R a fs = true
  · simp only [hk, ite_true]; exact h
  · simp only [hk]; exact entW_seats R X hX _ _ (thenW_seats R X hX _ _ _ h)

theorem settleC_seats {n : Nat} (R : Rules) (c : CS) (h : Seats n c.ps.s.g) : Seats n (settleC R c).ps.s.g := by
  unfold settleC; split
  · exact h
  · exact window_seats R.abil _ _ _ (syncSiegePending_seats c.ps.s h)

/-- 305.1: a land comes in under the player whose hand it was in -/
theorem landC_seats {n : Nat} (R : Rules) (c : CS) (pl i : Nat) (table : R.table.n ≤ n)
    (h : Seats n c.ps.s.g) : Seats n (landC R c pl i).ps.s.g := by
  unfold landC; split
  · exact h
  · rename_i o ho
    have hm := (findPlayableLand_loc R c.ps.s.g pl i o ho).1
    by_cases h1 : R.isLand o.p.name = true
    · by_cases h2 : landDest c.ps.s.g o.p.id o.zone = .battlefield
      · simp only [h1, h2, ne_eq, not_true_eq_false, ite_true, ite_false]
        let hooked := ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)
        change Seats n (toBf hooked (landEntryObject pl o))
        by_cases exile : o.zone = .exile
        · have controller := Nat.lt_of_lt_of_le (findPlayableLand_exile_seat R c.ps.s.g pl i o ho exile) table
          intro entrant member
          simp only [toBf, List.mem_append, List.mem_filter, List.mem_singleton] at member
          rcases member with ⟨present, _⟩ | rfl
          · exact h _ present
          · refine ⟨by simpa [landEntryObject, exile] using (h o hm).1, ?_⟩
            simp only [entCopy_ctrl, entO_ctrl, landEntryObject, exile, beq_self_eq_true, ite_true]
            exact controller
        · exact toBf_seats hooked _ o hm (by simp [D, landEntryObject, exile]) h
      · simp only [h1, h2, ne_eq, not_false_eq_true, ite_true]
        rw [first_run_other _ _ _ h2 (landDest_ns _ _ _).1 (landDest_ns _ _ _).2]
        exact moveFirst_seats _ _ _ h
    · simp only [h1, Bool.false_eq_true, ite_false]; exact h

theorem discardWithReplacement_seats {n : Nat} (g : Game) (pl id : Nat) (h : Seats n g) :
    Seats n (discardWithReplacement g pl id) := by
  unfold Seats
  rw [discardWithReplacement_objects]
  change Seats n (discardMove g pl id)
  rcases discardMove_cases g pl id with same | moved | ⟨card, present, _, mods, entered⟩
  · rwa [same]
  · rw [moved]; exact EffI.run_seats _ _ trivial h
  · rw [entered]
    unfold castFallbackEnter
    obtain ⟨_, finish⟩ := ReplStack.fin_eq (discWb g pl id) mods _
    rw [finish]
    exact toBf_seats _ card card present ⟨rfl, .inl rfl⟩ h

theorem discardTo_seats {n : Nat} (R : Rules) (pl : Nat) : ∀ (ids : List Nat) (g : Game), Seats n g → Seats n (discardTo R pl ids g)
  | [], _, h => h
  | i :: is, g, h => by
    unfold discardTo; simp only [List.foldl_cons]
    apply discardTo_seats R pl is
    split
    · exact discardWithReplacement_seats g pl i h
    · exact h

theorem discG_seats {n : Nat} (R : Rules) (p : TurnPos) (pl : Nat) (ids : List Nat) (g : Game) (h : Seats n g) :
    Seats n (discG R pl ids g) := by
  have h1 := discardTo_seats R pl ids g h
  unfold discG; dsimp only; split
  · exact h1
  · exact enter_seats { p with step := .cleanup } _ h1

theorem discTeamG_seats {n : Nat} (R : Rules) (p : TurnPos) (ap : Nat) (ids : List Nat)
    (g : Game) (h : Seats n g) : Seats n (discTeamG R ap ids g).1 :=
  discTeamG_preserves R ap ids g (Seats n) h
    (fun state pl hs => discardTo_seats R pl ids state hs)
    (fun state hs => enter_seats { p with step := .cleanup } state hs)

theorem skipX_ok {n : Nat} (R : Rules) (s : FC) (X : RCtx) (hX : RCtxOK n X) : RCtxOK n (skipX R s X) := by
  unfold skipX; split
  · refine ⟨?_, hX.2⟩; intro g ap e he; simp only [Option.some.injEq] at he; subst he; trivial
  · exact ⟨ReplKeep.drawWith_all (EffI.seatOK n) _ hX.1 (fun ap => ReplKeep.replT_seat n _ trivial), hX.2⟩

theorem backE_seatOK {n : Nat} (pl : Nat) : ∀ (ms acc : List Nat), (Dig.backE pl ms acc).seatOK n
  | [], _ => trivial
  | _ :: r, acc => ⟨trivial, fun _ => backE_seatOK pl r _⟩

theorem dig_seatOK {n : Nat} (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI)
    (ht : ∀ ms h, (take ms h).seatOK n) : ∀ (f : Nat) (ms : List Nat), (Dig.dig pl kb stop take f ms).seatOK n
  | 0, ms => backE_seatOK pl ms []
  | f + 1, ms => fun i => by
      show (if i == 1 then _ else _ : EffI).seatOK n
      split
      · exact ⟨trivial, fun _ => ht _ _⟩
      · split
        · exact ⟨trivial, fun _ => dig_seatOK pl kb stop take ht f _⟩
        · exact backE_seatOK pl ms []

/-- 702.85a: the engine's cascade names no new controller: always seat-safe -/
theorem cascLoop_seatOK {n : Nat} (R : Rules) (g : Game) (chs) (sid : Nat) : (Dig.cascLoop R g chs sid).seatOK n := by
  unfold Dig.cascLoop; split
  · trivial
  · refine dig_seatOK _ _ _ (Dig.cascTake _ _ _ R.smv) (fun ms h => ?_) _ _
    intro i
    show (if i == 0 then _ else _ : EffI).seatOK n
    split
    · exact ⟨trivial, backE_seatOK _ _ _⟩
    · exact backE_seatOK _ _ _

private theorem routeChoices_seat (n : Nat) :
    ∀ effect : EffI, effect.seatOK n → (PlayerControl.routeChoices effect).seatOK n
  | .choose _ _ _ _ _ _ next, h => fun i => routeChoices_seat n (next i) (h i)
  | .seq left right, h => ⟨routeChoices_seat n left h.1, routeChoices_seat n right h.2⟩
  | .under effect _, h => ⟨routeChoices_seat n effect h.1, h.2⟩
  | .bind effect next, h => ⟨routeChoices_seat n effect h.1, fun i => routeChoices_seat n (next i) (h.2 i)⟩
  | .look _ next, h => fun i => routeChoices_seat n (next i) (h i)
  | .lookToken read next, h => fun g => routeChoices_seat n (next (read g)) (h g)
  | .prims .., h | .primsK .., h | .leave .., h | .token .., h | .tokenOf .., h | .first .., h
  | .move .., h | .tap .., h | .control .., h | .animate .., h | .typeC .., h | .fromOut .., h
  | .joinAtk .., h | .desig .., h | .book .., h | .gen .., h | .lose .., h | .delay .., h
  | .attach .., h | .attachP .., h | .putOnto .., h | .putOntoC .., h | .destroy .., h
  | .sacrifice .., h | .bottom .., h | .arrange .., h | .prepareCopy .., h | .offerCopy .., h
  | .emblem .., h | .draw .., h => h

theorem rulesC_ok {n : Nat} (s : FC) (R : Rules) (hR : RulesOK n R) : RulesOK n (rulesC s R) := by
  refine ⟨fun k => ?_, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  show (effLoop s R k).seatOK n
  suffices safe : (effLoop0 s R k).seatOK n by
    intro start
    refine ⟨?_, trivial⟩
    unfold replaceLoopEffect
    split
    · exact ReplKeep.replT_seat n _ (routeChoices_seat n _ safe)
    · exact ReplKeep.rangedReplacement_seat n _ _ _ (routeChoices_seat n _ safe)
  unfold effLoop0; split
  · exact cascLoop_seatOK _ _ _ _
  refine hR.2.2.2.1 _ _ _ _ ?_
  let original := (s.cc.c.ps.s.spellCopies.lookup k.1).map (·.original)
  have chosen (chs : List (Nat × (Nat × Nat × List Tgt))) :
      (effChosen R chs s.kicks k s.dvs original).seatOK n := by
    simp only [effChosen]
    split
    · split
      · split
        · split
          · exact hR.2.1 _ _ _ _
          · exact hR.2.2.1 _ _ _ _ _
        · exact hR.2.1 _ _ _ _
      · exact hR.1 _
    · exact hR.1 _
  unfold spellEffects
  dsimp only
  split
  · exact chosen _
  · rename_i left right configured
    let halves := fusedHalfEffects s R k original left right
    change (halves.1.seq halves.2).seatOK n
    unfold halves fusedHalfEffects
    dsimp only
    cases fusedTargetSlices s R k (original.getD k.1) left right with
    | none => exact ⟨chosen _, chosen _⟩
    | some targets =>
      rcases targets with ⟨leftTargets, rightTargets⟩
      exact ⟨⟨trivial, chosen _, trivial⟩, ⟨trivial, chosen _, trivial⟩⟩

theorem seats_objs {n : Nat} {g g' : Game} (e : g'.objs = g.objs) (h : Seats n g) : Seats n g' :=
  fun o ho => h o (e ▸ ho)

/-- 613.7f: the new timestamp of a permanent turned face up keeps owners and controllers -/
theorem upG_seats {n : Nat} (g : Game) (i : Nat) (h : Seats n g) (choice : Option Nat := none) : Seats n (upG g i choice) := by
  intro o ho
  simp only [upG, StickerClock.renew, stampG, List.mem_map] at ho
  obtain ⟨x, hx, rfl⟩ := ho
  split
  · have kept := revealUp_kept g x
    rw [kept.2.2.2.1, kept.2.2.2.2]
    exact h x hx
  · exact h x hx

theorem megamorphCounter_seats {n : Nat} (g : Game) (i : Nat) (h : Seats n g) :
    Seats n (megamorphCounter g i) := by
  unfold megamorphCounter
  dsimp only
  have written : Seats n (ReplGame.wbG (ReplGame.traceG g (.prim i (.plus i 1))) g) := by
    unfold Seats
    rw [show (ReplGame.wbG (ReplGame.traceG g (.prim i (.plus i 1))) g).objs = g.objs from
      (ReplGame.wbG_book _ g).1] at ⊢
    exact h
  split
  · exact prim_seats _ _ _ written
  · exact written

theorem upReady_seats {n : Nat} (R : Rules) (cc : CC) (pl i : Nat) (h : Seats n cc.c.ps.s.g) :
    Seats n (upReady R cc pl i).c.ps.s.g := by
  have board : Seats n (upBoard R cc.c.ps.s.g i) := by
    unfold upBoard Seats
    dsimp only
    have face : Seats n (turnUpLogged cc.c.ps.s.g i (R.upChoice cc.c.ps.s.g i)) :=
      upG_seats _ i h (R.upChoice cc.c.ps.s.g i)
    split
    · exact megamorphCounter_seats _ i face
    · exact face
  exact board

theorem trigC_objs (abil fx once pre) (cc : CC) : (trigC abil fx once pre cc).c.ps.s.g.objs = cc.c.ps.s.g.objs := rfl
theorem withEvs_objs (cc : CC) (es) : (withEvs cc es).c.ps.s.g.objs = cc.c.ps.s.g.objs := rfl
theorem annW_objs (tgt legal) (cc : CC) : (annW tgt legal cc).c.ps.s.g.objs = cc.c.ps.s.g.objs := rfl
theorem prune_objs (gr) (cc : CC) : (tchPrune gr cc).c.ps.s.g.objs = cc.c.ps.s.g.objs := rfl

theorem fcAfterMove_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X)
    (ctr cpy dest tgt legal ap m) (cc after : CC) (h : Seats n after.c.ps.s.g) :
    Seats n (fcAfterMove R ctr cpy dest tgt legal X ap m cc after).c.ps.s.g :=
  have ha := seats_objs (annW_objs tgt legal _) (seats_objs (prune_objs R.trinst _) (seats_objs (withEvs_objs _ _) h))
  have h2 := cmove_seats R hR X hX ctr cpy dest tgt legal (.t (.check R.table.n ap)) _
    (seats_objs (trigC_objs R.abil R.tmore R.tonce cc.c.ps.s.g _) ha)
  have hb := seats_objs (annW_objs tgt legal _) (seats_objs (prune_objs R.trinst _) h2)
  cmove_seats R hR X hX ctr cpy dest tgt legal (.t (.check R.table.n ap)) _
    (seats_objs (trigC_objs R.abil R.tmore R.tonce _ _) hb)

private theorem capply_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X)
    (ctr cpy dest tgt legal m) (cc : CC) (h : Seats n cc.c.ps.s.g) :
    Seats n (capply R ctr cpy dest tgt legal X m cc).c.ps.s.g := by
  unfold capply; split
  · exact cmove_seats R hR X hX ctr cpy dest tgt legal m (costIn cc) h
  · exact cmove_seats R hR X hX ctr cpy dest tgt legal m cc h

theorem fcAct_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X)
    (ctr cpy dest tgt legal ap m) (cc : CC) (h : Seats n cc.c.ps.s.g) :
    Seats n (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g :=
  fcAfterMove_seats R hR X hX ctr cpy dest tgt legal ap m cc _
    (capply_seats R hR X hX ctr cpy dest tgt legal m cc h)

theorem fcCastAct_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X)
    (ctr cpy dest tgt legal ap pl card required choice) (cc result : CC)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result)
    (h : Seats n cc.c.ps.s.g) : Seats n result.c.ps.s.g := by
  rcases fcCastAct_cases R ctr cpy dest tgt legal X ap pl card required choice cc result success with
    rfl | ⟨effect, valid, rfl⟩
  · exact fcAct_seats R hR X hX ctr cpy dest tgt legal ap _ cc h
  · let move := CMove.t (.base (.cast pl card))
    have moved := capply_seats R hR X hX ctr cpy dest tgt legal move cc h
    exact fcAfterMove_seats R hR X hX ctr cpy dest tgt legal ap move cc _
      (tokGone_seats _ (EffI.run_seats effect _ (payE_seatOK valid) moved))

private theorem fcCastAct_seats_of_result {n : Nat} (R : Rules) (X : RCtx)
    (ctr cpy dest tgt legal ap pl card required choice) (cc : CC) (s : FC)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some s.cc)
    (rules : RulesOK n R) (ctx : RCtxOK n X) (h : Seats n cc.c.ps.s.g) :
    Seats n s.cc.c.ps.s.g :=
  fcCastAct_seats R rules X ctx ctr cpy dest tgt legal ap pl card required choice cc s.cc success h

/-- fcAct_seats for a result given by its cc (R27: the face-down marked castC input) -/
theorem fcAct_seats2 {n : Nat} (R : Rules) (X : RCtx) (ctr cpy dest tgt legal ap m) (cc : CC) (s2 : FC)
    (he : s2.cc = fcAct R ctr cpy dest tgt legal X ap m cc) (hR : RulesOK n R) (hX : RCtxOK n X)
    (h : Seats n cc.c.ps.s.g) : Seats n s2.cc.c.ps.s.g := by
  rw [he]; exact fcAct_seats R hR X hX ctr cpy dest tgt legal ap m cc h

/-- item 3 (R32): the cast marks and the generic cast cost part keep owners and controllers -/
theorem fdIn_seats {n : Nat} (R : Rules) (fd ok : Bool) (nm : Nat) (c : CS) (alt : Option Nat) (sp : Nat) (ad : List Nat) (gx : Option (Nat × Nat × Bool)) (asp : Option (Nat × Nat)) (ph : Nat × Nat)
    (h : Seats n c.ps.s.g) : Seats n (fdIn R fd ok nm c alt sp ad gx asp ph).ps.s.g := by
  obtain ⟨f, e, hk, _⟩ := fdIn_objs R fd ok nm c alt sp ad gx asp ph
  intro o' ho; rw [e] at ho; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
  rw [(hk x).2.2.2.1, (hk x).2.2.2.2]; exact h x hx

theorem saK_seats {n : Nat} (kind owner : Nat) (g0 g1 : Game) (base : Seats n g1) :
    Seats n (saK kind owner g0 g1) := by
  intro object member
  by_cases suspend : kind = 2
  · simp only [saK, suspend, if_true] at member
    unfold suspendEntry at member
    split at member
    · exact base _ member
    · split at member
      · exact base _ member
      · obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp member
        simpa only [(addTime_kept _ _ _).2.2.2.1, (addTime_kept _ _ _).2.2.2.2] using base _ belongs
  · exact base _ (by simpa [saK, suspend] using member)

theorem fcstep_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a)
    (s : FC) (i : FIn) (h : Seats n s.cc.c.ps.s.g) : Seats n (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), RulesOK n R' → Seats n (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s.g := fun R' tg' m hR' =>
    fcAct_seats R' hR' X hX ctr cpy dest tg' legal s.pos.active m s.cc h
  have hRC : RulesOK n (rulesC s R) := rulesC_ok s R hR
  unfold fcstep; dsimp only
  by_cases hd : s.cc.c.ps.stepDone = true
  · rw [if_pos hd]
    split
    · unfold discStep; split
      · dsimp only; split
        · exact discTeamG_seats R s.pos s.pos.active _ _ h
        · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ (discTeamG_seats R s.pos s.pos.active _ _ h)
      · exact h
    · exact settleC_seats R _ (advStepX_seats R _ (skipX_ok R s X hX) a (fsOf s) h)
  · rw [if_neg hd]
    split
    · split
      · exact h
      · rename_i mv tg _
        have hp : (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s.g = s.cc.c.ps.s.g := by unfold preAct; split <;> rfl
        exact fcAct_seats (rulesC s R) hRC X hX ctr cpy dest _ legal s.pos.active (.t (.base mv)) _ (hp ▸ h)
    · split; exact hcm _ _ _ hRC; exact h
    · split; exact hcm _ _ _ hRC; exact h
    · split; exact hcm _ _ _ hRC; exact h
    · rename_i i
      split
      · have after := landC_seats R s.cc.c (landActor R s i) i hR.2.2.2.2.2 h
        exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _
          (seats_objs (trigC_objs R.abil R.tmore R.tonce _ _) after)
      · exact h
    · split; exact hcm _ _ _ hRC; exact h
    · exact h
    · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ h
    · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ h
    · split
      · exact h
      · split
        · rename_i o _ _
          split
          · split
            · exact h
            · rename_i _ success
              refine fcCastAct_seats_of_result _ X ctr cpy dest _ legal s.pos.active _ _ _ _ _ _ success hRC hX ?_
              exact fdIn_seats _ _ _ o.p.name s.cc.c _ _ _ _ _ _ h
          · exact h
        · exact h
    · exact hcm _ _ _ hRC
    · split
      · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ (upReady_seats R s.cc _ _ h)
      · exact h
    · split
      · split
        · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _
            (saK_seats _ _ _ _ (moveFirst_seats _ _ _ h))
        · exact h
      · exact h
    · rename_i pl k
      split
      · refine cmove_seats R hR X hX ctr cpy dest tgt legal _ _ (seats_objs (trigC_objs R.abil R.tmore R.tonce _ _) ?_)
        have base : Seats n (specialActionBase (R.sa k) s.pos s.cc.c pl).ps.s.g := by
          intro o' ho
          obtain ⟨o, hm, rfl⟩ := List.mem_map.mp ho
          let paid := specialActionPayLife pl ((R.sa k).lifeFee s.pos s.cc.c.ps.s.g pl)
            (specialActionPaid (R.sa k) s.pos s.cc.c pl)
          change o ∈ paid.ps.s.g.objs at hm
          have keeps := (specialActionAt (R.sa k) s.pos).hh pl paid.ps.s.g o
          rw [specialActionPayLife_objs] at hm
          rw [keeps.2.2.2.1, keeps.2.2.2.2]
          exact h o hm
        apply seats_objs (g := (specialActionMove (R.sa k) s.pos s.cc.c pl).ps.s.g) rfl
        unfold specialActionMove
        dsimp only
        split
        · rename_i id htake
          exact EffI.run_seats (.fromOut pl (fun card => card.p.id == id) .hand) _
            (hR.2.2.2.2.1 k pl s.cc.c.ps.s.g id htake) base
        · split
          · exact base
          · exact discardWithReplacement_seats _ pl _ base
      · exact h

/-- THEOREM: whole games in the rules' turn order keep every owner and controller a seat -/
theorem fcrun_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), Seats n s.cc.c.ps.s.g → Seats n (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
  | [], _, h => h
  | i :: is, s, h => fcrun_seats R hR X hX ctr cpy dest tgt legal a is _ (fcstep_seats R hR X hX ctr cpy dest tgt legal a s i h)

theorem gstep_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a)
    (s : FC) (i : FIn) (h : Seats n s.cc.c.ps.s.g) : Seats n (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g := by
  unfold gstep; split
  · exact h
  · split
    · exact fcstep_seats R hR X hX ctr cpy dest tgt legal a s _ h
    · apply fcstepF_ind (fun s => Seats n s.cc.c.ps.s.g) R ctr cpy dest tgt legal X a
        (fun s i h => fcstep_seats R hR X hX ctr cpy dest tgt legal a s i h) _ s i h
      intro s j k transformed h o' ho
      obtain ⟨o, hm, rfl⟩ := faceIn_mem s j k transformed o' ho
      rw [(faceH_kept j k o).2.2.2.1, (faceH_kept j k o).2.2.2.2]
      exact h o hm

theorem grun_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), Seats n s.cc.c.ps.s.g → Seats n (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
  | [], _, h => h
  | i :: is, s, h => grun_seats R hR X hX ctr cpy dest tgt legal a is _ (gstep_seats R hR X hX ctr cpy dest tgt legal a s i h)

/-! ## 800.4a players leaving: their objects go, control returns to the owner -/

theorem back_D (pl : Nat) (o : GO) : D o (back pl o) := by
  unfold back leaveBack; split
  · exact ⟨rfl, Or.inr rfl⟩
  · exact D_refl o

theorem purge_seats {n : Nat} (pl : Nat) (s : WG) (h : Seats n s.g) : Seats n (purge pl s).g := by
  refine seats_of (g := s.g) ?_ h
  intro o' ho'
  obtain ⟨o, ho, _, e⟩ := (mem_leave pl s.g.objs o').mp ho'
  exact ⟨o, ho, e ▸ back_D pl o⟩

theorem purgeFold_seats {n : Nat} : ∀ (l : List Nat) (s : WG), Seats n s.g →
    Seats n (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s).g
  | [], _, h => h
  | p :: ps, s, h => by
    simp only [List.foldl_cons]
    apply purgeFold_seats ps
    split
    · exact purge_seats p s h
    · exact h

theorem purgeAll_seats {n : Nat} (s : WG) (h : Seats n s.g) : Seats n (purgeAll s).g :=
  purgeFold_seats _ s h

/-- 613.1b layer 2 keeps every controller a seat: a new controller owns some object (ctlIn) -/
theorem ctlIn_seat {n : Nat} {g : Game} {pl : Nat} (h : Seats n g) (hi : ctlIn g pl = true) : pl < n := by
  simp only [ctlIn, List.any_eq_true, beq_iff_eq] at hi
  obtain ⟨x, hx, rfl⟩ := hi; exact (h x hx).1

theorem ctlLive_seat {n : Nat} (g : Game) (o : GO) (h : Seats n g) (ho : o.p.ctrl < n) : ctlLive g o < n :=
  ctlLive_cases g o (· < n) (fun _ hi => ctlIn_seat h hi) ho (fun x hx => (h x hx).2) (Nat.lt_of_le_of_lt (Nat.zero_le _) ho)

theorem setCtl_seats {n : Nat} (g : Game) (h : Seats n g) : Seats n (setCtl g) := by
  intro o ho; obtain ⟨x, hx, rfl⟩ := GameLeaveAll.mem_setCtl ho
  unfold ctlO; split
  · have := ctlLive_seat g x h (h x hx).2
    split <;> exact ⟨(h x hx).1, by simpa [SB.Perm.setF, removeRingBearer] using this⟩
  · exact h x hx

theorem purgeFC_seats {n : Nat} (R : Rules) (s : FC) (h : Seats n s.cc.c.ps.s.g) : Seats n (purgeFC R s).cc.c.ps.s.g :=
  settleC_seats R (pcs s) (setCtl_seats _ (purgeAll_seats s.cc.c.ps.s h))

theorem annFC_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal)
    (s : FC) (h : Seats n s.cc.c.ps.s.g) : Seats n (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s.g := by
  unfold annFC; split
  · exact h
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => Seats n cc.c.ps.s.g)
      (fun cc hc => cmove_seats _ (rulesC_ok s R hR) X hX ctr cpy dest _ legal _ _ hc)
      annFuel s.cc h

theorem dropOne_seats {n : Nat} (g : Game) (f : Nat × Nat × Option Zone) (h : Seats n g) : Seats n (dropOne g f) := by
  unfold dropOne; split
  · exact h
  · split
    · exact h
    · rename_i legal
      simp only [not_or] at legal
      split
      · exact h
      · rename_i o ho
        obtain ⟨ext, _, outcome⟩ := castFallback_cases g _ _ _ legal
        rcases outcome with equal | ⟨dest, _, equal⟩ | ⟨mods, equal⟩
        · rwa [equal]
        · rw [equal]
          exact moveTo_seats _ o dest (find_mem _ _ _ ho).1 h
        · rw [equal]
          let base := { g with ext := ext }
          let hooked := ReplStack.hookG base o.p.id mods
          change Seats n (ReplStack.fin base mods (toBf hooked o))
          obtain ⟨_, finish⟩ := ReplStack.fin_eq base mods (toBf hooked o)
          rw [finish]
          exact toBf_seats hooked o o (find_mem _ _ _ ho).1 ⟨rfl, Or.inl rfl⟩ h

theorem dropFold_seats {n : Nat} : ∀ (fs : List (Nat × Nat × Option Zone)) (g : Game), Seats n g → Seats n (fs.foldl dropOne g)
  | [], _, h => h
  | f :: fs, g, h => dropFold_seats fs _ (dropOne_seats g f h)

/-- 608.2g: closing the free-cast window (fallback moves) introduces no player -/
theorem dropC_seats {n : Nat} (c : CS) (h : Seats n c.ps.s.g) : Seats n (dropC c).ps.s.g :=
  dropFold_seats c.ps.s.g.fcast c.ps.s.g h

/-- R35: the "any time" day/night step changes no owner or controller -/
theorem dnFC_seats {n : Nat} (X : RCtx) (t : FC) (h : Seats n t.cc.c.ps.s.g) : Seats n (dnFC X t).cc.c.ps.s.g :=
  dnTf_seats X _ _ h

theorem lstep_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a)
    (s : FC) (i : FIn) (h : Seats n s.cc.c.ps.s.g) : Seats n (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g := by
  unfold lstep; split
  · exact h
  · split
    · exact annFC_seats R hR X hX ctr cpy dest tgt legal _ (purgeFC_seats R _ (dnFC_seats X _
        (cmove_seats R hR X hX ctr cpy dest tgt legal _ _
          (seats_objs (trigC_objs R.abil R.tmore R.tonce s.cc.c.ps.s.g _) (dropC_seats s.cc.c h)))))
    · exact annFC_seats R hR X hX ctr cpy dest tgt legal _ (purgeFC_seats R _ (dnFC_seats X _ (gstep_seats R hR X hX ctr cpy dest tgt legal a s i h)))

/-- MAIN THEOREM: in whole games with players leaving (800.4a), from any start where every
object's owner and controller is a seat (< n), every reachable state keeps that, for any
inputs, provided the card effects and draw replacements only create tokens for / give control
to seats. Nothing else (zone moves, casting, copies, SBA deaths, leaving) can introduce a player. -/
theorem lrun_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), Seats n s.cc.c.ps.s.g → Seats n (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
  | [], _, h => h
  | i :: is, s, h => lrun_seats R hR X hX ctr cpy dest tgt legal a is _ (lstep_seats R hR X hX ctr cpy dest tgt legal a s i h)

end CR.SeatOK

import CR.DelsRun
import CR.OutsideGame
import CR.GameMain
import CR.OutsideRunP1
import CR.OutsideRunP2
set_option linter.deprecated false
-- part 3 of CR.OutsideRun (lines 253-388 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.OutsideRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK

theorem fcstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s :=
  Lib.fcstep_rel (OR) (fun _ => OR.same rfl) OR.after R X ctr cpy dest tgt legal a s i (hDelayed := fun _ _ => OR.same rfl) (hpay := fun w pl e h => OR.same (payE_outside pl e w.g h)) (h93 := fun _ _ _ => OR.same rfl)
    (cmove_or · X ctr cpy dest · legal) (trigC_or) (fun _ _ => by or_rfl) (fun _ _ _ => by or_rfl) (settleC_or R)
    (fun X' fs => advStepX_or R X' a fs) (landC_or R) (fun mv _ _ => by unfold preAct; split <;> or_rfl)
    (fun ids => OR.same (discTeamG_out R s.pos.active ids s.cc.c.ps.s.g))
    (fun _ => by or_rfl) (fun _ _ _ _ => by or_rfl) (fun _ => by or_rfl)
    (fun R' fd alt nm sp ad gx pl n => OR.same (by obtain ⟨d, k, q, t, u, x, e⟩ := castMark_shape R' fd alt nm s.cc.c.ps.s.g sp ad gx; show (phyG pl n (xcMark R' nm (castMark R' fd alt nm s.cc.c.ps.s.g sp ad gx))).outside = _; rw [show ∀ g, (phyG pl n g).outside = g.outside from fun g => by unfold phyG; split <;> rfl]; show (castMark R' fd alt nm s.cc.c.ps.s.g sp ad gx).outside = _; rw [e])) (fun _ _ _ _ _ _ => OR.same (by show (moveFirst _ _ _).outside = _; exact moveFirst_out _ _ _)) (fun _ _ => OR.same (specialActionPayLife_dkeeps _ _ _).outside)
    (fun w player id => run_outside_sub (.fromOut player (fun card => card.p.id == id) .hand) w.g)
    (fun w player id => OR.same (discardWithReplacement_out w.g player id))

/-- whole games in the rules' turn order keep OR -/
theorem fcrun_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by or_rfl
  | i :: is, s => (fcrun_or R X ctr cpy dest tgt legal a is _).after (fcstep_or R X ctr cpy dest tgt legal a s i)

theorem gstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · or_rfl
  · split
    · or_by fcstep_or R X ctr cpy dest tgt legal a s _
    · or_by GameValidAll.fcstepF_relW (OR) (fun _ => OR.same rfl) OR.after R ctr cpy dest tgt legal X a (fun s i => fcstep_or R X ctr cpy dest tgt legal a s i) (fun _ _ _ => by or_rfl) s i   -- R96

theorem grun_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by or_rfl
  | i :: is, s => (grun_or R X ctr cpy dest tgt legal a is _).after (gstep_or R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_or (pl : Nat) (s : WG) : OR s (purge pl s) := by or_rfl

theorem purgeFold_or : ∀ (l : List Nat) (s : WG),
    OR s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by or_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_or ps _).after ?_
    split <;> or_rfl

theorem purgeAll_or (s : WG) : OR s (purgeAll s) := purgeFold_or _ s

theorem purgeFC_or (R : Rules) (s : FC) : OR s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_or R (pcs s)).after (purgeAll_or s.cc.c.ps.s)

theorem annFC_or (R ctr cpy dest tgt legal X) (s : FC) :
    OR s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · or_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => OR s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_or _ X ctr cpy dest _ legal _ _).after ((trigC_or _ _ _ _ _).after (OR.after (OR.same rfl) h)))
      annFuel s.cc (by or_rfl)

/-- R35: the "any time" day/night step (FC.dn and Game.tback only) keeps the relation -/
theorem dnFC_or (X : RCtx) (t : FC) {a : WG} (h : OR a t.cc.c.ps.s) : OR a (dnFC X t).cc.c.ps.s :=
  (show OR t.cc.c.ps.s (dnFC X t).cc.c.ps.s by or_rfl).after h

theorem lstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · or_rfl
  · split
    · apply (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after (dnFC_or X _ _))
      exact OR.mid (cmove_or R X ctr cpy dest tgt legal _ _) rfl (dropC_out _)
    · exact (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after (dnFC_or X _ (gstep_or R X ctr cpy dest tgt legal a s i)))

/-- MAIN THEOREM: over whole games with players leaving, for any inputs and any cards, the
delayed triggers at the end were there at the start or are new (uid ≥ the start counter) -/
theorem lrun_or (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by or_rfl
  | i :: is, s => (lrun_or R ctr cpy dest tgt legal X a is _).after (lstep_or R X ctr cpy dest tgt legal a s i)


/-- MAIN (GAPS 284, 400.11c over whole games): whatever happens in a game (any inputs, cards,
choices, players leaving), the cards outside the game at the end are a sublist of those at the
start: nothing is ever added to or changed outside the game; cards only leave it, and only through
an explicit outside-card move in an effect or special action. -/
theorem outside_never_grows (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) :
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.outside.Sublist s.cc.c.ps.s.g.outside :=
  lrun_or R ctr cpy dest tgt legal X a is s

/-- a card outside the game at the end was there, unchanged, at the start -/
theorem outside_card_was_there (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (c : GO)
    (h : c ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.outside) : c ∈ s.cc.c.ps.s.g.outside :=
  (outside_never_grows R ctr cpy dest tgt legal X a is s).subset h

/-! ## GAPS 284 residual: no object of the game is ever in zone .outside

Effects naming .outside as destination (leave/first/move, a spell's dest) are refused (400.11b:
cards in the game stay in it; own call in HOLES-FILLED.md), so Valid₅ (part of the whole-game
invariant GameOK) states that every object in Game.objs is in a zone other than .outside: the
only cards outside the game are those in Game.outside. -/

/-- from any state satisfying the whole-game invariant, every input sequence keeps every object
of the game out of zone .outside -/
theorem never_in_outside_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (is : List FIn) (s : FC) (h : GameOK R.table.n s) :
    ∀ o ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.objs, o.zone ≠ .outside :=
  fun o ho => ((lrun_ok R hR X hX ctr cpy dest tgt legal a is s h).1.1.2.1.2.1 o ho).2

/-- MAIN (GAPS 284): from a fresh game, whatever the inputs, no object of the game is ever in
zone .outside -/
theorem never_in_outside (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn) :
    ∀ o ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.objs, o.zone ≠ .outside :=
  never_in_outside_ok R hR X hX ctr cpy dest tgt legal a is s (fresh_ok _ s hs)

end CR.OutsideRun

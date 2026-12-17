import CR.ReplNG
import CR.OutsideRun
import CR.Cascade
import CR.FcastRunP1
import CR.FcastRunP2
import CR.FcastRunP3
set_option linter.deprecated false
-- part 4 of CR.FcastRun (lines 454-602 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.FcastRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.GameMain CR.SeatOK CR.OutsideRun
variable {P : Pm → Prop}

theorem purgeFold_fr : ∀ (l : List Nat) (s : WG),
    FR P s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by fr_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_fr ps _).after ?_
    split <;> fr_rfl

theorem purgeAll_fr (s : WG) : FR P s (purgeAll s) := purgeFold_fr _ s

theorem purgeFC_fr (R : Rules) (s : FC) : FR P s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_fr R (pcs s)).after (purgeAll_fr s.cc.c.ps.s)

theorem annFC_fr (R ctr cpy dest tgt legal X) (hL : ∀ s y, NG P (effLoop s R y)) (hX : DrawNG P X) (s : FC) :
    FR P s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · fr_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => FR P s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_fr (rulesC s R) (hL s) X hX ctr cpy dest _ legal _ _).after ((trigC_fr _ _ _ _ _).after (FR.after (FR.same rfl) h)))
      annFuel s.cc (by fr_rfl)

/-- R35: the "any time" day/night step (FC.dn and Game.tback only) keeps the relation -/
theorem dnFC_fr (X : RCtx) (t : FC) {a : WG} (h : FR P a t.cc.c.ps.s) : FR P a (dnFC X t).cc.c.ps.s :=
  (show FR P t.cc.c.ps.s (dnFC X t).cc.c.ps.s by fr_rfl).after h

theorem lstep_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    FR P s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · fr_rfl
  · split
    · apply (annFC_fr R ctr cpy dest tgt legal X hL hX _).after ((purgeFC_fr R _).after (dnFC_fr X _ _))
      refine FR.after (cmove_fr R hR X hX ctr cpy dest tgt legal _ _) ?_
      intro x hx; change x ∈ ([] : List Pm) at hx; cases hx
    · exact (annFC_fr R ctr cpy dest tgt legal X hL hX _).after ((purgeFC_fr R _).after (dnFC_fr X _ (gstep_fr R hR hL X hX ctr cpy dest tgt legal a s i)))

/-- MAIN THEOREM (608.2g, whole games): for any inputs, cards, choices and players leaving, every
free-cast permission at the end was there at the start or was granted by an effect (P holds for
every permission an effect's bookkeeping adds) -/
theorem lrun_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X)
    (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), FR P s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by fr_rfl
  | i :: is, s => (lrun_fr R hR hL X hX ctr cpy dest tgt legal a is _).after (lstep_fr R hR hL X hX ctr cpy dest tgt legal a s i)

/-- THEOREM (608.2g): the closing input leaves no permission open, whatever SBAs and triggers
then do (they never add one; only an effect can) -/
theorem close_empties (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X)
    (ctr cpy dest tgt legal a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hn : (needProt s && !i.isProt) = false)
    (hw : waitF s = true) (hi : i.freeIn s.cc.c.ps.s.g = false) :
    ∀ x ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.fcast, P x := by
  intro x hx
  rw [FreeCast.lstep_decline R ctr cpy dest tgt legal X a s i hg hn hw hi] at hx
  have h1 : FR P (dropC s.cc.c).ps.s (dropFC R ctr cpy dest tgt legal X s).cc.c.ps.s :=
    (cmove_fr R hR X hX ctr cpy dest tgt legal (.t (.check R.table.n s.pos.active)) _).after
      (trigC_fr _ _ _ _ _)
  have h := (annFC_fr R ctr cpy dest tgt legal X hL hX _).after ((purgeFC_fr R (dnFC X (dropFC R ctr cpy dest tgt legal X s))).after (dnFC_fr X _ h1))
  rcases h x hx with h | h
  · simp [dropC, dropG] at h
  · exact h

/-- MAIN (608.2g whole-run): after the input that closes the free-cast window, in EVERY later
state of the game every permission was granted by an effect: no state-based action, trigger,
cast, combat step, turn step or player leaving adds one -/
theorem after_close (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X)
    (ctr cpy dest tgt legal a) (s : FC) (i : FIn) (is : List FIn)
    (hg : gameOver R.table.n s = false) (hn : (needProt s && !i.isProt) = false)
    (hw : waitF s = true) (hi : i.freeIn s.cc.c.ps.s.g = false) :
    ∀ x ∈ (lrun R ctr cpy dest tgt legal X a (i :: is) s).cc.c.ps.s.g.fcast, P x := by
  intro x hx
  rcases lrun_fr R hR hL X hX ctr cpy dest tgt legal a is _ x hx with h | h
  · exact close_empties R hR hL X hX ctr cpy dest tgt legal a s i hg hn hw hi x h
  · exact h

/-- MAIN (608.2g): when no effect grants (P = False: e.g. no discover/cascade/free-cast effect),
a closed window stays closed for the rest of the game -/
theorem closed_stays_closed (R : Rules) (hR : ∀ y, NG (fun _ => False) (R.eff y))
    (hL : ∀ s y, NG (fun _ => False) (effLoop s R y)) (X : RCtx) (hX : DrawNG (fun _ => False) X)
    (ctr cpy dest tgt legal a) (is : List FIn) (s : FC) (h0 : s.cc.c.ps.s.g.fcast = []) :
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.fcast = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  rcases lrun_fr R hR hL X hX ctr cpy dest tgt legal a is s x hx with h | h
  · rw [h0] at h; cases h
  · exact h

/-! ## the effects that grant: discover and cascade grant only their own kind -/

theorem grantTo_NG (pl h : Nat) (z : Option Zone) (hP : ∀ x : Pm, x.2.2 = z → P x) : NG P (Dig.grantTo pl h z) := by
  intro g x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr (hP _ rfl)

theorem backE_NG (pl : Nat) : ∀ (ms acc : List Nat), NG P (Dig.backE pl ms acc)
  | [], _ => trivial
  | _ :: r, _ => ⟨trivial, fun _ => backE_NG pl r _⟩

theorem dig_NG (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI)
    (ht : ∀ ms h, NG P (take ms h)) : ∀ (f : Nat) (ms : List Nat), NG P (Dig.dig pl kb stop take f ms)
  | 0, ms => backE_NG pl ms []
  | f + 1, ms => fun i => by
      show NG P (if i == 1 then _ else _ : EffI)
      split
      · exact ⟨trivial, fun _ => ht _ _⟩
      · split
        · exact ⟨trivial, fun _ => dig_NG pl kb stop take ht f _⟩
        · exact backE_NG pl ms []

/-- THEOREM (702.85a, 608.2g): cascade grants only permissions whose fallback is the library
bottom -/
theorem cascLoop_NG (R : Rules) (g : Game) (chs) (sid : Nat) (hP : ∀ x : Pm, x.2.2 = some .library → P x) :
    NG P (Dig.cascLoop R g chs sid) := by
  unfold Dig.cascLoop; split
  · trivial
  · refine dig_NG _ _ _ (Dig.cascTake _ _ _ R.smv) (fun ms h => ?_) _ _
    intro i
    show NG P (if i == 0 then _ else _ : EffI)
    split
    · exact ⟨grantTo_NG _ _ _ hP, backE_NG _ _ _⟩
    · exact backE_NG _ _ _

/-- THEOREM (701.57a, 608.2g): discover grants only permissions whose fallback is the hand -/
theorem discover_NG (pl k kb N : Nat) (isLand mv smv) (fuel : Nat) (hP : ∀ x : Pm, x.2.2 = some .hand → P x) :
    NG P (Discover.discover pl k kb N isLand mv smv fuel) := by
  refine dig_NG _ _ _ _ (fun ms h => ?_) _ _
  refine ⟨fun g x hx => .inl hx, fun i => ?_, backE_NG _ _ _⟩
  show NG P (if i == 0 then _ else _ : EffI)
  split
  · exact grantTo_NG _ _ _ hP
  · trivial

private theorem routeChoices_NG (P : Pm → Prop) : ∀ effect, NG P effect → NG P (PlayerControl.routeChoices effect)
  | .choose _ _ _ _ _ _ next, h => fun i => routeChoices_NG P (next i) (h i)
  | .seq left right, h => ⟨routeChoices_NG P left h.1, routeChoices_NG P right h.2⟩
  | .under effect _, h => routeChoices_NG P effect h
  | .bind effect next, h => ⟨routeChoices_NG P effect h.1, fun i => routeChoices_NG P (next i) (h.2 i)⟩
  | .look _ next, h => fun i => routeChoices_NG P (next i) (h i)
  | .lookToken _ next, h => fun profile => routeChoices_NG P (next profile) (h profile)
  | .prims .., h | .primsK .., h | .leave .., h | .token .., h | .tokenOf .., h | .first .., h
  | .move .., h | .tap .., h | .control .., h | .animate .., h | .typeC .., h | .fromOut .., h
  | .joinAtk .., h | .desig .., h | .book .., h | .gen .., h | .lose .., h | .delay .., h
  | .attach .., h | .attachP .., h | .putOnto .., h | .putOntoC .., h | .destroy .., h
  | .sacrifice .., h | .bottom .., h | .arrange .., h | .prepareCopy .., h | .offerCopy .., h
  | .emblem .., h | .draw .., h => h

/-- the loop's effect table grants only P-permissions when the card data does and P covers
cascade's library-bottom permissions -/
theorem effLoop_NG (R : Rules) (hctx : ∀ ap np k e, NG P e → NG P (R.effCtx ap np k e))
    (hR : ∀ y, NG P (R.eff y)) (hmx : ∀ k m x a, NG P (R.effMX k m x a)) (hdv : ∀ k m x a d, NG P (R.effDv k m x a d))
    (hP : ∀ x : Pm, x.2.2 = some .library → P x) : ∀ s y, NG P (effLoop s R y) := by
  intro s y
  suffices safe : NG P (effLoop0 s R y) by
    intro start
    refine ⟨?_, fun g x hx => .inl hx⟩
    unfold replaceLoopEffect
    split
    · exact ReplKeep.replT_NG P _ (routeChoices_NG P _ safe)
    · exact ReplKeep.rangedReplacement_NG P _ _ _ (routeChoices_NG P _ safe)
  unfold effLoop0; split
  · exact cascLoop_NG _ _ _ _ hP
  refine hctx _ _ _ _ ?_
  let original := (s.cc.c.ps.s.spellCopies.lookup y.1).map (·.original)
  have chosen (chs : List (Nat × (Nat × Nat × List Tgt))) :
      NG P (effChosen R chs s.kicks y s.dvs original) := by
    simp only [effChosen]
    split
    · split
      · split
        · split
          · exact hmx _ _ _ _
          · exact hdv _ _ _ _ _
        · exact hmx _ _ _ _
      · exact hR _
    · exact hR _
  unfold spellEffects
  dsimp only
  split
  · exact chosen _
  · rename_i left right configured
    let halves := fusedHalfEffects s R y original left right
    change NG P (halves.1.seq halves.2)
    unfold halves fusedHalfEffects
    dsimp only
    cases fusedTargetSlices s R y (original.getD y.1) left right with
    | none => exact ⟨chosen _, chosen _⟩
    | some targets =>
      rcases targets with ⟨leftTargets, rightTargets⟩
      simp only [NG, fusedTargetBook]
      refine ⟨⟨?_, chosen _, ?_⟩, ⟨?_, chosen _, ?_⟩⟩ <;>
        intro g x present <;> exact .inl present

end CR.FcastRun

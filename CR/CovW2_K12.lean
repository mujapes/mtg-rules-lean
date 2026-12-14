import CR.UpCostLoop
/-!
# W2 K12: turning face-down permanents face up (manifest, cloak, morph, disguise) on the loop

W2 hub pass (GameValidAllP3.upOK): the turn-face-up special action (`FIn.up pl i`) is refused for a
face-down permanent represented by an instant or sorcery card (701.40g, 701.58g: it is revealed and
stays face down). Everything else is R21/R23: the action is taken by the priority holder who controls
the face-down permanent, by its own procedure (Rules.mayUp) and its cost (Rules.upCost), paid from the
pool; no stack, no zone change. Quantified over every loop state and card data.
-/
namespace CR.CovW2_K12
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (701.40g, 701.58g): a manifested or cloaked permanent represented by an instant or sorcery
card is not turned face up: the special action leaves the loop state unchanged (no "turned face up"
trigger can fire, since nothing happens) -/
theorem nonperm_stays_down (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (o : GO) (ho : o ∈ s.cc.c.ps.s.g.objs) (hi : o.p.id = i) (hb : onBf o = true) (hn : o.p.nonperm = true) :
    fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [FaceUpLoop.fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  have : s.cc.c.ps.s.g.objs.any (fun o => o.p.id == i && onBf o && o.p.nonperm) = true :=
    List.any_eq_true.mpr ⟨o, ho, by simp [hi, hb, hn]⟩
  simp [upOK, this]

/-- the turn-face-up procedure of a manifested (or cloaked) creature card: available while i is face
down, its cost the card's mana cost (card data `mc`) -/
def manifestUp (isCreCard : Game → Nat → Bool) (mc : Game → Nat → Cost) (R : Rules) : Rules :=
  { R with mayUp := isCreCard, upCost := mc, upChoice := fun _ _ => none, upMega := fun _ _ => false }

/-- THEOREM (701.40b, 701.58b): any time they have priority, a player may turn a manifested (cloaked)
permanent they control face up if it is a creature card, by paying its mana cost: the loop takes the
special action (the face-down record is gone, the pool pays exactly the mana cost) without using the
stack, and does nothing for a card that is not a creature card -/
theorem manifest_up (isCreCard : Game → Nat → Bool) (mc : Game → Nat → Cost) (R ctr cpy dest tgt legal X a) (s : FC)
    (pl i : Nat) (hd : s.cc.c.ps.stepDone = false) :
    (isCreCard s.cc.c.ps.s.g i = false →
      fcstep (manifestUp isCreCard mc R) ctr cpy dest tgt legal X a s (.up pl i) = s) ∧
    (∀ p', pl = s.cc.c.ps.holder → upOK (manifestUp isCreCard mc R) s.cc.c.ps.s.g pl i = true →
      upPay (manifestUp isCreCard mc R) s.cc.c pl i = some p' →
      fcstep (manifestUp isCreCard mc R) ctr cpy dest tgt legal X a s (.up pl i) =
        { s with cc := (CMove.t (.check (manifestUp isCreCard mc R).table.n s.pos.active)).apply (manifestUp isCreCard mc R) ctr cpy dest tgt legal X
                       { s.cc with c := setGame (upG s.cc.c.ps.s.g i) (upPaid (manifestUp isCreCard mc R) s.cc.c pl i) } } ∧
      (upG s.cc.c.ps.s.g i).down.any (·.1 == i) = false ∧
      upPay (manifestUp isCreCard mc R) s.cc.c pl i = payS s.cc.c pl (mc s.cc.c.ps.s.g i)) := by
  refine ⟨fun hc => ?_, fun p' hh hu hp => ⟨UpCostLoop.up_accepted _ ctr cpy dest tgt legal X a s pl i hd hh hu p' hp,
    FaceUpLoop.upG_up _ _, rfl⟩⟩
  rw [FaceUpLoop.fcstep_up _ ctr cpy dest tgt legal X a s pl i hd]
  simp [upOK, manifestUp, hc]

/-- a card that is both manifested and has morph (or disguise) may be turned face up by either procedure:
the card data's procedure is the disjunction, its cost the one of the procedure used (choice `useM`) -/
def eitherUp (isCreCard hasM useM : Game → Nat → Bool) (mc mcost : Game → Nat → Cost) (R : Rules) : Rules :=
  { R with mayUp := fun g i => (isCreCard g i && !useM g i) || (hasM g i && useM g i),
           upCost := fun g i => if useM g i then mcost g i else mc g i
           upChoice := fun g i => if useM g i then R.upChoice g i else none
           upMega := fun g i => useM g i && R.upMega g i }

/-- THEOREM (701.40c, 701.58c, 701.40d, 701.58d): a manifested or cloaked card with morph or disguise may be
turned face up by its morph/disguise procedure (paying that cost, even if it is not a creature card) or
by the manifest procedure (a creature card, paying its mana cost) -/
theorem either_procedure (isCreCard hasM useM : Game → Nat → Bool) (mc mcost : Game → Nat → Cost) (R : Rules) (g : Game) (c : CS) (pl i : Nat) :
    ((eitherUp isCreCard hasM useM mc mcost R).mayUp g i = true ↔
      (isCreCard g i = true ∧ useM g i = false) ∨ (hasM g i = true ∧ useM g i = true)) ∧
    (useM c.ps.s.g i = true → upPay (eitherUp isCreCard hasM useM mc mcost R) c pl i = payS c pl (mcost c.ps.s.g i)) ∧
    (useM c.ps.s.g i = false → upPay (eitherUp isCreCard hasM useM mc mcost R) c pl i = payS c pl (mc c.ps.s.g i)) := by
  refine ⟨?_, fun h => by simp [upPay, eitherUp, h], fun h => by simp [upPay, eitherUp, h]⟩
  simp only [eitherUp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']

/-- THEOREM (708.7): spells normally can't be turned face up: only a permanent on the battlefield is (a
face-down spell on the stack is not on the battlefield, so the action does nothing) -/
theorem spell_not_up (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hn : ∀ o ∈ s.cc.c.ps.s.g.objs, o.p.id = i → onBf o = false) :
    fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s :=
  FaceUpLoop.up_needs_control R ctr cpy dest tgt legal X a s pl i hd (fun o ho hi hb => absurd hb (by rw [hn o ho hi]; simp))

/-- THEOREM (702.168d): a face-down permanent with disguise is turned face up, any time its controller has
priority, by paying its disguise cost (card data procedure `hasD`, cost `dc`), as a special action -/
theorem disguise_up (hasD : Game → Nat → Bool) (dc : Game → Nat → Cost) (R ctr cpy dest tgt legal X a) (s : FC)
    (pl i : Nat) (hd : s.cc.c.ps.stepDone = false) :
    (hasD s.cc.c.ps.s.g i = false → fcstep (manifestUp hasD dc R) ctr cpy dest tgt legal X a s (.up pl i) = s) ∧
    (upPay (manifestUp hasD dc R) s.cc.c pl i = none → fcstep (manifestUp hasD dc R) ctr cpy dest tgt legal X a s (.up pl i) = s) ∧
    upPay (manifestUp hasD dc R) s.cc.c pl i = payS s.cc.c pl (dc s.cc.c.ps.s.g i) :=
  ⟨(manifest_up hasD dc R ctr cpy dest tgt legal X a s pl i hd).1,
   fun hp => UpCostLoop.up_unpaid _ ctr cpy dest tgt legal X a s pl i hd hp, rfl⟩

end CR.CovW2_K12

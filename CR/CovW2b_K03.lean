import CR.CovW2_K22
/-!
# W2b K03: timing windows relative to combat (506.8) for spells and abilities; boast

W2b hub pass: the cast input's gate reads the card's own window `Rules.castWhen nm pos g` (turn
position, game), and the loop's activation check (`actBlocked`) reads `Rules.actWhen o k pos g` for an
ability of a permanent. The windows of 506.8 are given by the loop's own step order (`stepCode`, the
code of the 603.2b begin events). Quantified over every rules record, loop state and input.
-/
namespace CR.CovW2b_K03
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- "only before [step] begins" / "only after [step] has begun" / "only during combat" -/
def beforeStep (st : Step) (pos : TurnPos) : Bool := decide (stepCode pos.step < stepCode st)
def fromStep (st : Step) (pos : TurnPos) : Bool := decide (stepCode st ≤ stepCode pos.step)
def inCombat (pos : TurnPos) : Bool :=
  decide (stepCode .beginCombat ≤ stepCode pos.step) && decide (stepCode pos.step ≤ stepCode .endCombat)

/-- SCHEMA (506.8): a spell whose own window is closed now is not cast: the loop state is unchanged -/
theorem window_closed (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hw : R.castWhen o.p.name s.pos s.cc.c.ps.s.g = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s :=
  CovW2_K22.gate_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [castGate, hw])

/-- THEOREM (506.8a): "cast only before attackers are declared": refers to the declare attackers step
beginning, whether or not any attacker is declared: from the declare attackers step on (in this
combat and after it) the cast does nothing; "only after": nothing before that step begins -/
theorem before_after_attackers (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (R.castWhen o.p.name = (fun pos _ => beforeStep .attackers pos) → stepCode .attackers ≤ stepCode s.pos.step →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (R.castWhen o.p.name = (fun pos _ => fromStep .attackers pos) → stepCode s.pos.step < stepCode .attackers →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) :=
  ⟨fun hR h => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, beforeStep]; omega),
   fun hR h => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, fromStep]; omega)⟩

/-- THEOREM (506.8b): the same for "before / after blockers are declared" (the declare blockers step) -/
theorem before_after_blockers (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (R.castWhen o.p.name = (fun pos _ => beforeStep .blockers pos) → stepCode .blockers ≤ stepCode s.pos.step →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (R.castWhen o.p.name = (fun pos _ => fromStep .blockers pos) → stepCode s.pos.step < stepCode .blockers →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) :=
  ⟨fun hR h => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, beforeStep]; omega),
   fun hR h => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, fromStep]; omega)⟩

/-- THEOREM (506.8c): "cast only during combat": refused outside the combat phase's steps; inside them
the window is open in every combat phase of the turn (it reads the step, not which combat it is) -/
theorem during_combat (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hR : R.castWhen o.p.name = (fun pos _ => inCombat pos)) :
    (inCombat s.pos = false → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (∀ (pos : TurnPos) (g : Game), (pos.step = .beginCombat ∨ pos.step = .attackers ∨ pos.step = .blockers ∨ pos.step = .damage ∨ pos.step = .endCombat) →
      R.castWhen o.p.name pos g = true) :=
  ⟨fun h => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, h]),
   fun pos g h => by rw [hR]; rcases h with h | h | h | h | h <;> simp [inCombat, h, stepCode]⟩

/-! ## abilities -/

/-- SCHEMA (506.8g, 602.5): an ability of a permanent whose own window or condition is closed now is not
activated: the loop state is unchanged -/
theorem act_window_closed (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat) (tg : Option (List Tgt)) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (ho : findBf s.cc.c.ps.s.g src = some o)
    (hw : R.actWhen o k s.pos s.cc.c.ps.s.g = false) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s := by
  have hb : actBlocked R s (.act pl src k cs) = true := by simp [actBlocked, ho, hw]
  simp [fcstep, hd, hb]

/-- THEOREM (506.8g): abilities that may be activated only before/after a point of combat follow the
same windows as spells: before attackers are declared, refused from that step on; during combat only,
refused outside it -/
theorem ability_windows (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat) (tg : Option (List Tgt)) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (ho : findBf s.cc.c.ps.s.g src = some o) :
    (R.actWhen o k = (fun pos _ => beforeStep .attackers pos) → stepCode .attackers ≤ stepCode s.pos.step →
      fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s) ∧
    (R.actWhen o k = (fun pos _ => inCombat pos) → inCombat s.pos = false →
      fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s) :=
  ⟨fun hR h => act_window_closed R ctr cpy dest tgt legal X a s pl src k cs tg o hd ho (by simp [hR, beforeStep]; omega),
   fun hR h => act_window_closed R ctr cpy dest tgt legal X a s pl src k cs tg o hd ho (by simp [hR, h])⟩

/-- 702.142a: "this creature attacked this turn": an attack declaration naming it in this turn's log -/
def attackedTurn (g : Game) (id : Nat) : Bool :=
  (g.evs.drop g.tst).any fun e => match e with
    | .attacks a => a == id
    | _ => false

/-- THEOREM (702.142a): a boast ability (card data: actWhen of its index kb = attacked this turn, and a
limit of once each turn, Ab.perTurn = 1) can't be activated if the creature did not attack this turn, nor
a second time in a turn -/
theorem boast (R ctr cpy dest tgt legal X a) (s : FC) (pl src kb : Nat) (cs : List Nat) (tg : Option (List Tgt)) (o : GO) (ab : Ab)
    (hd : s.cc.c.ps.stepDone = false) (ho : findBf s.cc.c.ps.s.g src = some o)
    (hR : R.actWhen o kb = fun _ g => attackedTurn g o.p.id) (ha : (R.abG o (abNow R.ab s.cc.c.ps.s.g o.p))[kb]? = some ab)
    (hp : ab.perTurn = some 1) :
    (attackedTurn s.cc.c.ps.s.g o.p.id = false → fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src kb cs) tg) = s) ∧
    ((src, kb) ∈ s.acts → fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src kb cs) tg) = s) := by
  refine ⟨fun h => act_window_closed R ctr cpy dest tgt legal X a s pl src kb cs tg o hd ho (by simp [hR, h]), fun h => ?_⟩
  have hl : 1 ≤ (s.acts.filter (· == (src, kb))).length := by
    have : (src, kb) ∈ s.acts.filter (· == (src, kb)) := List.mem_filter.mpr ⟨h, by simp⟩
    exact List.length_pos_of_mem this
  have hb : actBlocked R s (.act pl src kb cs) = true := by simp [actBlocked, ho, ha, hp, hl]
  simp [fcstep, hd, hb]

/-- THEOREM (702.142b): "boasting" is activating the boast ability: when the activation goes through, the
loop records exactly that ability of that creature as activated this turn (FC.acts), which is what any
effect referring to a creature boasting reads -/
theorem boasted (s r : FC) (pl src kb : Nat) (cs : List Nat)
    (hg : s.cc.c.ps.s.stack.length < r.cc.c.ps.s.stack.length) :
    recAct s r (.act pl src kb cs) = (src, kb) :: s.acts := by
  simp [recAct, hg]

end CR.CovW2b_K03

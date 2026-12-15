import CR.GameValidAllP4
/-!
# W0 K01: loop framing on the machine (step order, refused inputs, land window)

All statements are about the game loop `fcstep` and its step advance `advanceG`.
-/
namespace CR.CovW0_K01
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (501.1): the beginning phase runs untap, upkeep, draw in this order: the step advance
takes untap to upkeep and (except for the opening turn in a two-player or Two-Headed Giant game) upkeep to draw -/
theorem beginning_order (n : Nat) (g : Game) (a : Bool) (p : TurnPos) :
    (p.step = .untap → (advanceG n g a p).step = .upkeep) ∧
    (p.step = .upkeep → ¬ (p.turn = 1 ∧ (n = 2 ∨ sharedPoison g = true)) → (advanceG n g a p).step = .draw) := by
  constructor
  · intro h; simp [advanceG, advance, h, Step.next]
  · intro h hf
    have : (p.turn == 1 && n == 2) = false := by simp; intro h1; exact fun h2 => hf ⟨h1, Or.inl h2⟩
    have ho : ¬ (sharedPoison g = true ∧ p.turn = 1) := fun h => hf ⟨h.2, Or.inr h.1⟩
    simp [advanceG, advance, h, this, ho]

/-- THEOREM (505.2): a main phase has no steps: the advance leaves main1 for beginning of combat
and main2 for the end step, in the same turn with the same active player -/
theorem main_no_steps (n : Nat) (g : Game) (a : Bool) (p : TurnPos) :
    (p.step = .main1 → advanceG n g a p = { p with step := .beginCombat }) ∧
    (p.step = .main2 → advanceG n g a p = { p with step := .endStep }) := by
  constructor <;> intro h <;> simp [advanceG, advance, h, Step.next]

/-- THEOREM (734.1): an action the loop refuses (blocked, illegal targets, or an illegal group) is
reversed entirely: the state after the input is the state before it -/
theorem illegal_reversed (R ctr cpy dest tgt legal X a) (s : FC) (mv tg)
    (hd : s.cc.c.ps.stepDone = false)
    (hb : actBlocked R s mv || actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g mv ||
          actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) mv) :
    fcstep R ctr cpy dest tgt legal X a s (.m mv tg) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hb, Bool.true_or, ite_true]

/-- THEOREM (734.2): after a reversed action the player who had priority still has it, with the
same pass count, and may act again -/
theorem illegal_keeps_priority (R ctr cpy dest tgt legal X a) (s : FC) (mv tg)
    (hd : s.cc.c.ps.stepDone = false)
    (hb : actBlocked R s mv || actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g mv ||
          actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) mv) :
    (fcstep R ctr cpy dest tgt legal X a s (.m mv tg)).cc.c.ps.holder = s.cc.c.ps.holder ∧
    (fcstep R ctr cpy dest tgt legal X a s (.m mv tg)).cc.c.ps.passes = s.cc.c.ps.passes ∧
    (fcstep R ctr cpy dest tgt legal X a s (.m mv tg)).cc.c.ps.stepDone = false := by
  rw [illegal_reversed R ctr cpy dest tgt legal X a s mv tg hd hb]; exact ⟨rfl, rfl, hd⟩

/-- THEOREM (505.6b): the loop lets a land be played only in a main phase, by the active player
holding priority, with an empty stack and a land play left; otherwise the input changes nothing -/
theorem land_window (R ctr cpy dest tgt legal X a) (s : FC) (i : Nat)
    (hd : s.cc.c.ps.stepDone = false)
    (hc : fcstep R ctr cpy dest tgt legal X a s (.land i) ≠ s) :
    (s.pos.step = .main1 ∨ s.pos.step = .main2) ∧ activeLandPriority s = true ∧
    s.cc.c.ps.s.stack = [] ∧ landUses s.cc.c.ps.s.g (landActor R s i) < landsAllowed R s.cc.c.ps.s.g (landActor R s i) := by
  by_cases hm : mayLandF R s i = true
  · simp only [mayLandF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hm
    exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2, hm.1.2⟩
  · exact absurd (by simp only [Bool.not_eq_true] at hm; simp only [fcstep, hd, Bool.false_eq_true, ite_false, hm, Bool.false_and]) hc

/-- THEOREM (609.3): an effect that attempts something impossible does only as much as possible:
an instruction on a permanent that is not there (counters, damage) does nothing, and the rest of
the effect's instructions still happen, in order -/
theorem as_much_as_possible (src : Nat) (g : Game) (t k n : Nat) (rest : List Prim) (hp : present g t = false) :
    runPrims src g (.ctr t k n :: rest) = runPrims src g rest ∧
    runPrims src g (.plus t n :: rest) = runPrims src g rest ∧
    runPrims src g (.minus t n :: rest) = runPrims src g rest := by
  simp [runPrims, List.foldl, prim, hp]
end CR.CovW0_K01

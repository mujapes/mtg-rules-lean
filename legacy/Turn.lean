/-! Turn structure (500-514) and priority passing (117.3-117.4, 405.5).
Claims proved:
 1. step order is a fixed linear sequence ending at cleanup (500.1).
 2. priority: with N players, N consecutive passes with an empty stack end the
    step; with a nonempty stack they resolve the top object (117.4) — and the
    pass counter never exceeds N (no stuck state). -/

inductive Step where
  | untap | upkeep | draw | main1 | beginCombat | attackers | blockers
  | damage | endCombat | main2 | endStep | cleanup
deriving DecidableEq, Repr

def Step.idx : Step → Nat
  | .untap => 0 | .upkeep => 1 | .draw => 2 | .main1 => 3 | .beginCombat => 4
  | .attackers => 5 | .blockers => 6 | .damage => 7 | .endCombat => 8
  | .main2 => 9 | .endStep => 10 | .cleanup => 11

def Step.next : Step → Option Step
  | .untap => some .upkeep | .upkeep => some .draw | .draw => some .main1
  | .main1 => some .beginCombat | .beginCombat => some .attackers
  | .attackers => some .blockers | .blockers => some .damage
  | .damage => some .endCombat | .endCombat => some .main2
  | .main2 => some .endStep | .endStep => some .cleanup | .cleanup => none

/-- 1. next strictly advances the index, so a turn has at most 12 steps. -/
theorem next_advances (s t : Step) (h : s.next = some t) : t.idx = s.idx + 1 := by
  cases s <;> simp [Step.next] at h <;> subst h <;> rfl

theorem only_cleanup_ends (s : Step) : s.next = none ↔ s = .cleanup := by
  cases s <;> simp [Step.next]

/-! 2. Priority. State: number of players `n`, consecutive passes `p`, stack size. -/
structure Pri where
  n : Nat        -- players in game, ≥ 1
  p : Nat        -- consecutive passes so far
  stack : Nat
deriving Repr

inductive Out where
  | cont (q : Pri)     -- next player gets priority
  | resolveTop (q : Pri)
  | endStep

/-- a player passes priority (117.3d, 117.4) -/
def pass (q : Pri) : Out :=
  if q.p + 1 < q.n then .cont { q with p := q.p + 1 }
  else if q.stack > 0 then .resolveTop { q with p := 0, stack := q.stack - 1 }
  else .endStep

/-- a player takes an action: pass counter resets (117.3c) -/
def act (q : Pri) (pushes : Nat) : Pri := { q with p := 0, stack := q.stack + pushes }

theorem pass_bounded (q : Pri) (_hp : q.p < q.n) :
    ∀ q', pass q = .cont q' → q'.p < q'.n := by
  intro q' h; unfold pass at h
  split at h
  · cases h; simp; omega
  · split at h <;> cases h

/-- If every player keeps passing, the step ends or the stack shrinks within n passes. -/
def passes : Nat → Pri → Out
  | 0, q => .cont q
  | k+1, q => match pass q with
    | .cont q' => passes k q'
    | o => o

theorem passes_gen : ∀ (k : Nat) (q : Pri), q.p + k = q.n → k ≥ 1 →
    (∃ q', passes k q = .resolveTop q' ∧ q'.stack + 1 = q.stack) ∨
    (passes k q = .endStep ∧ q.stack = 0) := by
  intro k
  induction k with
  | zero => intro q _ h; omega
  | succ k ih =>
    intro q hk _
    simp only [passes]
    unfold pass
    by_cases h1 : q.p + 1 < q.n
    · simp only [h1, ite_true]
      have := ih { q with p := q.p + 1 } (by simp; omega) (by omega)
      simpa using this
    · simp only [h1, ite_false]
      by_cases h2 : q.stack > 0
      · left; simp only [h2, ite_true]; exact ⟨_, rfl, by simp; omega⟩
      · right; simp only [h2, ite_false]; exact ⟨trivial, by omega⟩

/-- 2. With p = 0, n consecutive passes either resolve the top of the stack or end the step. -/
theorem all_pass_progress (q : Pri) (hn : q.n ≥ 1) (h0 : q.p = 0) :
    (∃ q', passes q.n q = .resolveTop q' ∧ q'.stack + 1 = q.stack) ∨
    (passes q.n q = .endStep ∧ q.stack = 0) :=
  passes_gen q.n q (by omega) hn

/-!
# 406.4 face-down cards in exile: piles, looking, random choice (R25, GAPS 320)

Each face-down exiled card carries a pile key (when it was exiled, how it was exiled). A player told to
choose an exiled card may pick a specific face-down card only if allowed to look at it; otherwise they
pick a pile and the card is the pile's member at a random index (the die/random source is an input,
as everywhere in the model). When the choice is part of a cost, the card is revealed only after the
cost is paid (601.2i): `revealAt` is after payment.

R26 (GAPS 320): on the loop the piles are Game.dpile and the look permissions Game.dlook, written by
FaceDownLoop.exileFDP and read through FaceDownLoop.exPiles/mayLook (loop_no_look, loop_pile_member).
-/
namespace CR.FDPiles

structure Card where
  id   : Nat
  key  : Nat × Nat    -- (time exiled, how exiled): 406.4 pile
  deriving DecidableEq, Repr

/-- 406.4: the pile of key k -/
def pile (ex : List Card) (k : Nat × Nat) : List Card := ex.filter (·.key == k)

inductive Pick | card (id : Nat) | pile (k : Nat × Nat)

/-- 406.4: resolve a pick; `may id` = the player may look at that card; `rnd` = the random index -/
def choose (ex : List Card) (may : Nat → Bool) (rnd : Nat) : Pick → Option Card
  | .card i => if may i then ex.find? (·.id == i) else none
  | .pile k => let p := pile ex k; if h : p.length = 0 then none else some (p[rnd % p.length]'(Nat.mod_lt _ (by omega)))

/-- 406.4: a specific face-down card can't be named without permission to look at it -/
theorem no_look_no_card (ex : List Card) (may : Nat → Bool) (rnd i : Nat) (h : may i = false) :
    choose ex may rnd (.card i) = none := by simp [choose, h]

/-- with permission, the named card is the one chosen -/
theorem look_card (ex : List Card) (may : Nat → Bool) (rnd i : Nat) (h : may i = true) (c : Card)
    (hc : choose ex may rnd (.card i) = some c) : c.id = i ∧ c ∈ ex := by
  simp only [choose, h, if_true] at hc
  have := List.find?_some hc
  exact ⟨by simpa using this, List.mem_of_find?_eq_some hc⟩

/-- 406.4: a card chosen from a pile comes from that pile -/
theorem pile_member (ex : List Card) (may : Nat → Bool) (rnd : Nat) (k : Nat × Nat) (c : Card)
    (hc : choose ex may rnd (.pile k) = some c) : c ∈ ex ∧ c.key = k := by
  simp only [choose] at hc
  split at hc
  · cases hc
  · simp only [Option.some.injEq] at hc
    subst hc
    have hm := List.getElem_mem (l := pile ex k) (Nat.mod_lt rnd (by omega))
    simp only [pile, List.mem_filter, beq_iff_eq] at hm
    exact hm

/-- 406.4: every member of a nonempty pile can be the random result (the choice is random among all) -/
theorem pile_all_reachable (ex : List Card) (may : Nat → Bool) (k : Nat × Nat) (j : Nat)
    (hj : j < (pile ex k).length) : choose ex may j (.pile k) = some ((pile ex k)[j]) := by
  simp only [choose]
  split
  · omega
  · simp [Nat.mod_eq_of_lt hj]

/-- an empty pile (no such cards) gives nothing -/
theorem pile_empty (ex : List Card) (may : Nat → Bool) (rnd : Nat) (k : Nat × Nat)
    (h : pile ex k = []) : choose ex may rnd (.pile k) = none := by simp [choose, h]

/-- 406.4: cards exiled at different times or in different ways are never in the same pile -/
theorem piles_separate (ex : List Card) (k k' : Nat × Nat) (h : k ≠ k') (c : Card)
    (hc : c ∈ pile ex k) : c ∉ pile ex k' := by
  simp only [pile, List.mem_filter, beq_iff_eq] at *
  intro ⟨_, e⟩; exact h (hc.2.symm.trans e)

/-- 406.4 / 601.2i: as part of a cost, the reveal happens after the payment step -/
def revealAt (payStep : Nat) : Nat := payStep + 1

theorem reveal_after (payStep : Nat) : payStep < revealAt payStep := Nat.lt_succ_self _

end CR.FDPiles

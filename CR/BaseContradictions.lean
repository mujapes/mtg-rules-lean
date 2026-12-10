/-!
# Contradictions in the base Comprehensive Rules (R78, RULES-LEDGER.md)

For four ledger rows of kind CONTRADICTION, the two LITERAL readings are written as small Prop
specifications over a minimal abstract structure (not the game model: the point is the rule text, and
the model already encodes only the patched reading). Each `contra_Lnnn` proves the two readings cannot
both hold in one concrete situation that a real game reaches; each `patched_Lnnn` exhibits a concrete
model of our patched reading (so the patch is consistent there).

Faithfulness (these are interpretations of English, honest notes):
* L020 (302.4 vs 208.3): faithful. 302.4 is read as "anything with P/T is a creature", with no zone
  restriction (the text has none). A reader who silently restricts 302.4 to the battlefield removes
  the clash; that restriction is exactly our patch.
* L015 (120.4a vs 120.10): faithful for the deathtouch case. Both rules say what "excess damage" IS;
  read as definitions of ONE quantity they disagree (deathtouch, 3 damage to a 3-toughness creature:
  120.4a gives 2, 120.10 gives 0). If they are read as two different terms the clash is only of naming.
* L011 (104.2a vs 104.3f): partly faithful. 104.2a's "overrides all effects that would preclude
  that player from winning" is read as "when every opponent has left, you win" even if you lose at
  the same moment; a reader may say a player who loses is no longer "still in the game", which
  removes the clash (that reading is our patch, 104.3f wins). R79: the CR supports the second
  reading (104.5 "If a player loses the game, that player leaves the game"; the glossary entry
  "Lose the Game" only refers to rule 104), so the ledger files HOLES 17 as AMBIGUOUS:
  `contra_L011` = variant A (loser still in the game: clash), `variantB_L011` = variant B (consistent).
* R79 re-judged the other five R78 CONTRADICTION rows (HOLES 2, 16, 45, 62, 98) as not
  contradictions (RULES-LEDGER.md "Re-judged"), so none of them is formalised here.
* L027 (506.4c vs 509.1a): faithful. 506.4c "may be blocked" read as: some potential blocker is
  allowed to block it; 509.1a read as: a creature may block only an attacker attacking its controller,
  a planeswalker they control or a battle they protect. The attacker attacks nothing.
-/
namespace CR.BaseContradictions

/-! ## L020: 302.4 vs 208.3 (power/toughness of a noncreature card off the battlefield) -/
structure Obj where
  creature : Bool
  onBf : Bool
  printedPT : Bool

/-- 302.4 literal: only creatures have power/toughness. -/
def R302_4 (hasPT : Obj → Prop) : Prop := ∀ o, hasPT o → o.creature = true
/-- 208.3 literal (second sentence): a noncreature object off the battlefield with printed P/T has it. -/
def R208_3 (hasPT : Obj → Prop) : Prop :=
  ∀ o, o.creature = false → o.onBf = false → o.printedPT = true → hasPT o

/-- A Vehicle card in a graveyard (reached in any game where a Vehicle is milled). -/
def vehicleInGy : Obj := ⟨false, false, true⟩

theorem contra_L020 (hasPT : Obj → Prop) : ¬ (R302_4 hasPT ∧ R208_3 hasPT) := by
  intro ⟨a, b⟩
  have := a _ (b vehicleInGy rfl rfl rfl)
  exact Bool.noConfusion this

/-- Patched reading: 302.4 holds on the battlefield; off it, 208.3 decides. -/
def patchedPT (o : Obj) : Prop := o.creature = true ∨ (o.onBf = false ∧ o.printedPT = true)

theorem patched_L020 :
    R208_3 patchedPT ∧ (∀ o, o.onBf = true → patchedPT o → o.creature = true) := by
  refine ⟨fun o _ h2 h3 => Or.inr ⟨h2, h3⟩, fun o h1 h => ?_⟩
  rcases h with h | ⟨h2, _⟩
  · exact h
  · rw [h1] at h2; exact Bool.noConfusion h2

/-! ## L015: 120.4a vs 120.10 ("excess damage" defined twice) -/
/-- 120.4a literal: with deathtouch, damage beyond 1 is excess (no damage marked yet). -/
def R120_4a (ex : Nat → Nat → Bool → Nat) : Prop := ∀ dmg tough, 0 < tough → ex dmg tough true = dmg - 1
/-- 120.10 literal: excess = damage beyond lethal = toughness minus marked damage (deathtouch not named). -/
def R120_10 (ex : Nat → Nat → Bool → Nat) : Prop := ∀ dmg tough dt, ex dmg tough dt = dmg - tough

/-- A deathtouch source deals 3 damage to an undamaged 3-toughness creature. -/
theorem contra_L015 (ex : Nat → Nat → Bool → Nat) : ¬ (R120_4a ex ∧ R120_10 ex) := by
  intro ⟨a, b⟩
  have h1 := a 3 3 (by decide)
  rw [b] at h1
  exact absurd h1 (by decide)

/-- Patched reading (HOLES 29 "two functions"): one for assignment/redirect, one for triggers. -/
def exAssign (dmg tough : Nat) (dt : Bool) : Nat := if dt then dmg - 1 else dmg - tough
def exTrigger (dmg tough : Nat) (_dt : Bool) : Nat := dmg - tough

theorem patched_L015 : R120_4a exAssign ∧ R120_10 exTrigger :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## L011: 104.2a vs 104.3f (last opponent leaves at the moment you lose) -/
inductive Res | win | lose deriving DecidableEq

structure Moment where
  oppsGone : Bool
  youLose : Bool

/-- 104.2a literal: all opponents gone -> you win, overriding anything that precludes winning. -/
def R104_2a (res : Moment → Res) : Prop := ∀ m, m.oppsGone = true → res m = .win
/-- 104.3f literal: win and lose at the same time -> lose. -/
def R104_3f (res : Moment → Res) : Prop := ∀ m, m.youLose = true → res m = .lose

/-- Two-player game: both players reach 0 life in the same combat damage step. -/
theorem contra_L011 (res : Moment → Res) : ¬ (R104_2a res ∧ R104_3f res) := by
  intro ⟨a, b⟩
  have h := (a ⟨true, true⟩ rfl).symm.trans (b ⟨true, true⟩ rfl)
  exact Res.noConfusion h

/-- Patched reading (104.3f wins): 104.2a holds only for a player who does not lose at that moment. -/
def patchedRes (m : Moment) : Res := if m.youLose then .lose else .win

theorem patched_L011 :
    R104_3f patchedRes ∧ (∀ m, m.oppsGone = true → m.youLose = false → patchedRes m = .win) :=
  ⟨fun m h => by simp [patchedRes, h], fun m _ h => by simp [patchedRes, h]⟩

/-- Variant B of 104.2a (R79): "a player still in the game" excludes a player who loses at that
moment (104.5: a player who loses the game leaves it). 104.2a then speaks only of non-losers. -/
def R104_2a_B (res : Moment → Res) : Prop :=
  ∀ m, m.oppsGone = true → m.youLose = false → res m = .win

/-- Variant B is consistent with 104.3f: the concrete `patchedRes` satisfies both. -/
theorem variantB_L011 : R104_2a_B patchedRes ∧ R104_3f patchedRes :=
  ⟨fun m _ h => by simp [patchedRes, h], fun m h => by simp [patchedRes, h]⟩

/-! ## L027: 506.4c vs 509.1a (attacker whose attacked object left) -/
structure Atk where
  /-- what it attacks: `none` after 506.4c removed its planeswalker/battle -/
  defender : Option Nat
  /-- the player it was declared attacking through (508.1b), kept by the model -/
  declared : Nat

/-- 506.4c literal: such an attacker may still be blocked (by some blocker's controller). -/
def R506_4c (canBlock : Nat → Atk → Prop) : Prop := ∀ a, a.defender = none → ∃ p, canBlock p a
/-- 509.1a literal: player p's creature may block a only if a attacks p (or what p controls/protects). -/
def R509_1a (canBlock : Nat → Atk → Prop) : Prop := ∀ p a, canBlock p a → a.defender = some p

/-- Reached: a creature attacks a planeswalker that is removed during the declare-attackers step. -/
theorem contra_L027 (canBlock : Nat → Atk → Prop) : ¬ (R506_4c canBlock ∧ R509_1a canBlock) := by
  intro ⟨a, b⟩
  obtain ⟨p, hp⟩ := a ⟨none, 1⟩ rfl
  have h : (none : Option Nat) = some p := b p _ hp
  cases h

/-- Patched reading (blkDef, REWORDS 57): blocker's controller = current defender, else declared one. -/
def patchedBlock (p : Nat) (a : Atk) : Prop := a.defender.getD a.declared = p

theorem patched_L027 :
    R506_4c patchedBlock ∧ (∀ p a, a.defender ≠ none → patchedBlock p a → a.defender = some p) := by
  refine ⟨fun a h => ⟨a.declared, by simp [patchedBlock, h]⟩, fun p a h hb => ?_⟩
  cases hd : a.defender with
  | none => exact absurd hd h
  | some q => simp [patchedBlock, hd] at hb; rw [hb]

end CR.BaseContradictions

/-! Consistency: 506.4c vs 509.1a (HOLES #57).
 506.4c: an attacker whose planeswalker/battle left combat attacks nothing, "It may be blocked."
 509.1a: a player may block only a creature attacking that player, a PW they control,
         or a battle they protect.
Proved: (1) the two rules as written contradict; (2) the perfected 509.1a
(also allow blocking an attacker whose DECLARED defending player is you, 508.5)
is consistent with 506.4c and (3) refines 509.1a wherever the attacker still
attacks something. -/

abbrev Player := Nat

inductive Tgt where
  | player (p : Player) | pw (ctrl : Player) | battle (prot : Player)
deriving DecidableEq

structure Attacker where
  tgt : Option Tgt        -- none = removed target (506.4c)
  declaredDef : Player    -- defending player at declaration (508.5)

/-- player that 509.1a lets block, from the current attack target -/
def Tgt.blocker : Tgt → Player
  | .player p => p | .pw c => c | .battle q => q

def may509 (b : Player) (a : Attacker) : Prop :=
  match a.tgt with
  | some t => t.blocker = b
  | none => False

/-- 506.4c: some player may block it -/
def may506 (a : Attacker) : Prop := ∃ b, may509 b a

/-- 1. contradiction: for an attacker with no target, 506.4c's claim fails under 509.1a. -/
theorem contra (a : Attacker) (h : a.tgt = none) : ¬ may506 a := by
  intro ⟨b, hb⟩; simp [may509, h] at hb

/-- perfected 509.1a -/
def mayP (b : Player) (a : Attacker) : Prop :=
  match a.tgt with
  | some t => t.blocker = b
  | none => a.declaredDef = b

/-- 2. consistency: every attacker can be blocked by someone under the perfected rule -/
theorem consistent (a : Attacker) : ∃ b, mayP b a := by
  cases h : a.tgt with
  | none => exact ⟨a.declaredDef, by simp [mayP, h]⟩
  | some t => exact ⟨t.blocker, by simp [mayP, h]⟩

/-- 3. refinement: identical to 509.1a whenever 509.1a is defined (target present) -/
theorem refines (b : Player) (a : Attacker) (t : Tgt) (h : a.tgt = some t) :
    mayP b a ↔ may509 b a := by simp [mayP, may509, h]

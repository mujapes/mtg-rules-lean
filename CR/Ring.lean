/-!
# 701.54 the Ring tempts you
* 54c first time: get The Ring emblem; each temptation raises the level (abilities unlock at
  2,3,4 temptations; more than 4 adds nothing new)
* 54a choose a creature you control (if any) as Ring-bearer; replaces the old one
* 54a/b bearer ends when another player gains control; not copiable
* 54d "whenever the Ring tempts you" triggers even if no creature could be chosen
-/
namespace CR.Ring

structure St where
  level : Nat := 0            -- times tempted (0 = no emblem)
  bearer : Option Nat := none

def tempt (yours : List Nat) (choice : Option Nat) (s : St) : St :=
  { level := s.level + 1,
    bearer := match choice with
      | some c => if yours.contains c then some c else s.bearer.filter yours.contains
      | none => s.bearer.filter yours.contains }

/-- number of Ring abilities active: min level 4 -/
def abilities (s : St) : Nat := min s.level 4

theorem tempt_counts (y : List Nat) (c : Option Nat) (s : St) : (tempt y c s).level = s.level + 1 := rfl

theorem new_bearer (y : List Nat) (c : Nat) (s : St) (h : y.contains c = true) : (tempt y (some c) s).bearer = some c := by
  simp only [tempt, h, if_true]

theorem filt (p : Nat → Bool) (o : Option Nat) (b : Nat) (h : o.filter p = some b) : p b = true := by
  cases o with
  | none => simp [Option.filter] at h
  | some a => simp only [Option.filter] at h; split at h <;> simp_all

/-- the bearer is always one of your creatures -/
theorem bearer_yours (y : List Nat) (c : Option Nat) (s : St) (b : Nat) (h : (tempt y c s).bearer = some b) :
    y.contains b = true := by
  cases c with
  | none => exact filt _ _ _ h
  | some a =>
    simp only [tempt] at h
    by_cases ha : y.contains a = true
    · rw [if_pos ha] at h; injection h with h; subst h; exact ha
    · rw [if_neg ha] at h; exact filt _ _ _ h

theorem abilities_cap (y : List Nat) (c : Option Nat) (s : St) (h : 4 ≤ s.level) :
    abilities (tempt y c s) = abilities s := by simp [abilities, tempt]; omega

/-- control change: lose bearer status (54a) -/
def lostControl (s : St) (x : Nat) : St := { s with bearer := s.bearer.filter (· != x) }
theorem lost_clears (s : St) (x : Nat) : (lostControl s x).bearer ≠ some x := by
  simp [lostControl, Option.filter]; split <;> simp_all
end CR.Ring

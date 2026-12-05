/-!
# 717 Class cards
* 717.2a "Level N" ability: level becomes N, only if level is N-1 (and sorcery speed)
* abilities of every level ≤ current are active (cumulative)
* 717.2d no level designation => treated as 1
-/
namespace CR.Cls

def lvl (l : Option Nat) : Nat := l.getD 1

def levelUp (l : Option Nat) (n : Nat) : Option Nat := if lvl l + 1 = n then some n else l

def active (l : Option Nat) (bars : List (Nat × Nat)) : List Nat := (bars.filter (·.1 ≤ lvl l)).map (·.2)

theorem default_one : lvl none = 1 := rfl

/-- you can't skip a level -/
theorem no_skip (l : Option Nat) (n : Nat) (h : lvl l + 1 ≠ n) : levelUp l n = l := by simp [levelUp, h]

theorem step (l : Option Nat) : lvl (levelUp l (lvl l + 1)) = lvl l + 1 := by simp [levelUp, lvl]

/-- levelling up never loses an ability (cumulative) -/
theorem cumulative (l : Option Nat) (n : Nat) (bars : List (Nat × Nat)) (a : Nat) (h : a ∈ active l bars) :
    a ∈ active (levelUp l n) bars := by
  unfold levelUp; split
  · rename_i hn; simp only [active, List.mem_map, List.mem_filter, decide_eq_true_eq] at *
    obtain ⟨x, ⟨hx, hle⟩, rfl⟩ := h; refine ⟨x, ⟨hx, ?_⟩, rfl⟩; simp only [lvl, Option.getD_some]; omega
  · exact h
end CR.Cls

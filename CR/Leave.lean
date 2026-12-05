import CR.Commander
/-!
# 800.4a a player leaves a multiplayer game

In order: (1) every object the player OWNS leaves the game; (2) control-changing effects
giving them control end — modelled by returning control to the owner; (3) their stack
objects not represented by cards cease to exist (covered: an ability has no GO here, so it
goes with the stack entry); (4) anything still under their control is exiled.
Not a state-based action; priority moves on to the next player still in (117 via Priority).
-/
namespace CR.Gm
open CR

def leaveObjs (pl : Nat) (os : List GO) : List GO :=
  let kept := os.filter fun o => o.owner != pl                          -- (1)
  let back := kept.map fun o => if o.p.ctrl == pl then { o with p := { o.p with ctrl := o.owner } } else o  -- (2)
  back.map fun o => if o.p.ctrl == pl then { o with zone := .exile } else o   -- (4) (none remain after (2))

def leave (g : Game) (pl : Nat) : Game :=
  { g with objs := leaveObjs pl g.objs,
           pls := g.pls.modify pl fun p => { p with lost := true } }

/-! ## Theorems (all states) -/

/-- after leaving, nothing in the game is owned by that player -/
theorem leave_no_owned (g : Game) (pl : Nat) : ∀ o ∈ (leave g pl).objs, o.owner ≠ pl := by
  intro o ho
  simp only [leave, leaveObjs, List.mem_map, List.mem_filter] at ho
  obtain ⟨b, ⟨a, ⟨_, hk⟩, rfl⟩, rfl⟩ := ho
  simp at hk; by_cases hc : a.p.ctrl = pl <;> simp_all

/-- after leaving, nothing in the game is controlled by that player -/
theorem leave_no_control (g : Game) (pl : Nat) : ∀ o ∈ (leave g pl).objs, o.p.ctrl ≠ pl := by
  intro o ho
  simp only [leave, leaveObjs, List.mem_map, List.mem_filter] at ho
  obtain ⟨b, ⟨a, ⟨_, hk⟩, rfl⟩, rfl⟩ := ho
  simp at hk; by_cases hc : a.p.ctrl = pl <;> simp_all

/-- other players' own objects they control are untouched -/
theorem leave_others (g : Game) (pl : Nat) (o : GO) (ho : o ∈ g.objs) (hw : o.owner ≠ pl) (hc : o.p.ctrl ≠ pl) :
    o ∈ (leave g pl).objs := by
  simp only [leave, leaveObjs, List.mem_map, List.mem_filter]
  refine ⟨o, ⟨o, ⟨ho, by simpa using hw⟩, by simp [hc]⟩, by simp [hc]⟩

/-! ## 800.4a priority skips players who left; 104.2a last player standing wins -/

def isIn (pls : List SB.Pl) (i : Nat) : Bool := match pls[i]? with | some p => !p.lost | none => false

/-- next seat after `cur` (turn order, wrapping) that is still in; `cur` itself last. -/
def nextIn (pls : List SB.Pl) (cur : Nat) : Nat :=
  let n := pls.length
  match (List.range n).find? (fun k => isIn pls ((cur + 1 + k) % n)) with
  | some k => (cur + 1 + k) % n
  | none => cur

theorem nextIn_in (pls : List SB.Pl) (cur : Nat) (h : ∃ k, k < pls.length ∧ isIn pls ((cur + 1 + k) % pls.length) = true) :
    isIn pls (nextIn pls cur) = true := by
  unfold nextIn
  cases hf : (List.range pls.length).find? (fun k => isIn pls ((cur + 1 + k) % pls.length)) with
  | some k => have h2 := List.find?_some hf; simp only [hf]; exact h2
  | none =>
    obtain ⟨k, hk, hi⟩ := h
    have := List.find?_eq_none.mp hf k (List.mem_range.mpr hk); simp_all

def inPlayers (pls : List SB.Pl) : List Nat := (List.range pls.length).filter (isIn pls)

/-- 104.2a: the game is won when exactly one player remains -/
def winner (pls : List SB.Pl) : Option Nat := match inPlayers pls with | [w] => some w | _ => none

theorem winner_is_in (pls : List SB.Pl) (w : Nat) (h : winner pls = some w) : isIn pls w = true := by
  unfold winner at h; split at h
  · rename_i hl; cases h
    have : w ∈ inPlayers pls := by rw [hl]; simp
    simp [inPlayers, List.mem_filter] at this; exact this.2
  · cases h

theorem winner_alone (pls : List SB.Pl) (w : Nat) (h : winner pls = some w) : inPlayers pls = [w] := by
  unfold winner at h; split at h
  · rename_i hl; cases h; exact hl
  · cases h

end CR.Gm

import CR.Commander
/-!
# 800.4a a player leaves a multiplayer game

In order: (1) every object the player owns outside ante leaves the game; (2) control-changing effects
giving them control end — modelled by returning control to the owner; (3) their stack
objects not represented by cards cease to exist (covered: an ability has no GO here, so it
goes with the stack entry); (4) anything still under their control is exiled.
Not a state-based action; priority moves on to the next player still in (117 via Priority).
-/
namespace CR.Gm
open CR

/-- Ante cards stay with the same owner and identity when anyone leaves. -/
def leaveBack (pl : Nat) (o : GO) : GO :=
  if o.zone != .ante && o.p.ctrl == pl then { o with p := { o.p with ctrl := o.owner } } else o

def leaveObjs (pl : Nat) (os : List GO) : List GO :=
  (os.filter fun o => o.owner != pl || o.zone == .ante).map (leaveBack pl)

def leave (g : Game) (pl : Nat) : Game :=
  { g with objs := leaveObjs pl g.objs,
           pls := g.pls.modify pl fun p => { p with lost := true } }

theorem mem_leaveObjs (pl : Nat) (os : List GO) (next : GO) :
    next ∈ leaveObjs pl os ↔ ∃ o ∈ os, (o.owner ≠ pl ∨ o.zone = .ante) ∧ leaveBack pl o = next := by
  simp [leaveObjs, List.mem_map, List.mem_filter, and_assoc]

/-- 800.4n: an ante card remains the same object on departure. -/
theorem leave_ante (pl : Nat) (os : List GO) (o : GO) (present : o ∈ os) (ante : o.zone = .ante) :
    o ∈ leaveObjs pl os := by
  exact (mem_leaveObjs _ _ _).2 ⟨o, present, .inr ante, by simp [leaveBack, ante]⟩

/-- All surviving objects outside ante belong to players still in the game. -/
theorem leave_no_owned (g : Game) (pl : Nat) :
    ∀ o ∈ (leave g pl).objs, o.zone ≠ .ante → o.owner ≠ pl := by
  intro o member notAnte
  obtain ⟨original, _, kept, rfl⟩ := (mem_leaveObjs _ _ _).1 member
  by_cases ante : original.zone = .ante
  · simp [leaveBack, ante] at notAnte
  · unfold leaveBack
    split <;> exact kept.resolve_right ante

theorem leave_no_control (g : Game) (pl : Nat) :
    ∀ o ∈ (leave g pl).objs, o.zone ≠ .ante → o.p.ctrl ≠ pl := by
  intro o member notAnte
  obtain ⟨original, _, kept, rfl⟩ := (mem_leaveObjs _ _ _).1 member
  by_cases ante : original.zone = .ante
  · simp [leaveBack, ante] at notAnte
  · by_cases controls : original.p.ctrl = pl
    · simpa [leaveBack, ante, controls] using kept.resolve_right ante
    · simp [leaveBack, ante, controls]

/-- Other players' own objects they control are untouched. -/
theorem leave_others (g : Game) (pl : Nat) (o : GO) (ho : o ∈ g.objs) (hw : o.owner ≠ pl) (hc : o.p.ctrl ≠ pl) :
    o ∈ (leave g pl).objs := by
  exact (mem_leaveObjs _ _ _).2 ⟨o, ho, .inl hw, by simp [leaveBack, hc]⟩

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

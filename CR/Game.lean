import CR.SBA
import CR.Zones
/-!
# One game state for all zones — state-based actions across zones

Objects in every zone; the battlefield is a *view* (`bfView`) used by SBA.lean's rules.
Adds what needed all zones:
* 704.5d a token in a zone other than the battlefield ceases to exist
* 704.5e a copy of a spell outside the stack ceases to exist
* 704.5f-k,m,s: permanents that die/are sacrificed/put into the graveyard really move there
  (zone change; a token that moves there then ceases at the next check)
Termination over ALL game states: measure = 2·(battlefield weight) + objects about to
cease + players still in the game.
Simplification noted in HOLES-FILLED.md: the moved object keeps its id here (400.7 new
identity is Zones.move; joining them is the next step).
-/
namespace CR.Gm
open CR.SB

structure GO where
  zone  : Zone
  token : Bool := false
  copy  : Bool := false      -- a copy of a spell (or of a card), 704.5e
  p     : Perm

structure Game where
  objs : List GO
  pls  : List Pl

def onBf (o : GO) : Bool := o.zone == .battlefield

def bfView (g : Game) : G := { pls := g.pls, bf := (g.objs.filter onBf).map (·.p) }

/-- 704.5d / 704.5e -/
def ceases (o : GO) : Bool :=
  (o.token && o.zone != .battlefield) || (o.copy && o.zone != .stack && o.zone != .battlefield)

/-- per-object SBA result: `none` = ceases to exist. -/
def act (V : G) (o : GO) : Option GO :=
  if onBf o then
    if dies V o.p then some { o with zone := .graveyard, p := { o.p with attached := none } }
    else some { o with p := fixP V o.p }
  else if ceases o then none else some o

def applies (g : Game) : Bool := SB.applies (bfView g) || g.objs.any ceases

def step (g : Game) : Game :=
  if applies g then
    { pls := g.pls.map (fun p => if loses p then { p with lost := true } else p),
      objs := g.objs.filterMap (act (bfView g)) }
  else g

/-! ## measure -/

def m (o : GO) : Nat := (if onBf o then 2 * w o.p else 0) + (if ceases o then 1 else 0)
def M (l : List GO) : Nat := (l.map m).sum
def mo : Option GO → Nat | none => 0 | some o => m o

def μ (g : Game) : Nat := M g.objs + (g.pls.filter fun p => !p.lost).length

theorem w_pos (p : Perm) : 1 ≤ w p := by unfold w; omega

theorem act_le (V : G) (o : GO) : mo (act V o) ≤ m o := by
  unfold act; by_cases hb : onBf o = true
  · rw [if_pos hb]; split
    · have := w_pos o.p; have hz : o.zone = .battlefield := by simpa [onBf] using hb
      simp [mo, m, onBf, ceases, hz]; split <;> omega
    · have := w_fix V o.p; have hz : o.zone = .battlefield := by simpa [onBf] using hb
      simp [mo, m, onBf, ceases, hz]; omega
  · rw [if_neg hb]; split
    · simp [mo]
    · simp [mo]

/-- strict decrease for every object that an SBA touches. -/
theorem act_lt (V : G) (o : GO)
    (h : (onBf o && (dies V o.p || chg V o.p)) || ceases o = true) : mo (act V o) < m o := by
  unfold act; by_cases hb : onBf o = true
  · rw [if_pos hb]
    have hc : ceases o = false := by simp [onBf] at hb; simp [ceases, hb]
    have hw := w_pos o.p
    split
    · rename_i hd; simp only [mo, m]; simp [onBf] at hb ⊢; simp [hb, ceases]; split <;> omega
    · rename_i hd
      have hch : chg V o.p = true := by simp_all
      have := w_fix_lt V o.p hch
      simp only [mo, m]; simp [onBf] at hb ⊢; simp [hb, ceases]; omega
  · rw [if_neg hb]
    have hc : ceases o = true := by simp_all
    rw [if_pos hc]; simp [mo, m, hc]

theorem M_le (V : G) : ∀ l : List GO, M (l.filterMap (act V)) ≤ M l
  | [] => by simp [M]
  | o :: os => by
    have h1 := act_le V o; have h2 := M_le V os
    simp only [List.filterMap_cons]
    cases ha : act V o with
    | none => simp [ha, mo] at h1; simp [M] at *; omega
    | some o' => simp [ha, mo] at h1; simp [M] at *; omega

theorem M_lt (V : G) : ∀ l : List GO,
    l.any (fun o => (onBf o && (dies V o.p || chg V o.p)) || ceases o) = true →
    M (l.filterMap (act V)) < M l
  | [], h => by simp at h
  | o :: os, h => by
    have h1 := act_le V o; have h2 := M_le V os
    simp only [List.filterMap_cons]
    by_cases ho : ((onBf o && (dies V o.p || chg V o.p)) || ceases o) = true
    · have := act_lt V o ho
      cases ha : act V o with
      | none => simp [ha, mo] at this; simp [M] at *; omega
      | some o' => simp [ha, mo] at this; simp [M] at *; omega
    · have h' : os.any (fun o => (onBf o && (dies V o.p || chg V o.p)) || ceases o) = true := by
        simp only [List.any_cons, Bool.or_eq_true] at h; rcases h with h | h
        · exact absurd (by simp only [Bool.or_eq_true]; exact h) ho
        · exact h
      have := M_lt V os h'
      cases ha : act V o with
      | none => simp [ha, mo] at h1; simp [M] at *; omega
      | some o' => simp [ha, mo] at h1; simp [M] at *; omega

theorem dec (g : Game) (h : applies g = true) : μ (step g) < μ g := by
  unfold μ step; rw [if_pos h]; simp only
  have l1 := live_le g.pls
  have m1 := M_le (bfView g) g.objs
  unfold applies SB.applies at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((hp | hd) | hc) | hz
  · have := live_lt g.pls hp; omega
  · obtain ⟨q, hq, hdq⟩ := List.any_eq_true.mp hd
    simp only [bfView, List.mem_map, List.mem_filter] at hq; obtain ⟨o, ⟨ho, hob⟩, rfl⟩ := hq
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [hob, hdq]⟩); omega
  · obtain ⟨q, hq, hcq⟩ := List.any_eq_true.mp hc
    simp only [bfView, List.mem_map, List.mem_filter] at hq; obtain ⟨o, ⟨ho, hob⟩, rfl⟩ := hq
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [hob, hcq]⟩); omega
  · obtain ⟨o, ho, hco⟩ := List.any_eq_true.mp hz
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [hco]⟩); omega

def sys : SBASys Game where
  sba := step
  applies := applies
  μ := μ
  dec := dec
  idle := fun g h => by unfold step; rw [if_neg (by simp [h])]

/-- 704.5d/e after the loop: no token outside the battlefield, no spell copy outside the
stack, and the battlefield view satisfies every SBA.lean conclusion. -/
theorem settled (g : Game) :
    (sbaFix sys g).objs.all (fun o => !ceases o) = true ∧ SB.applies (bfView (sbaFix sys g)) = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  refine ⟨?_, this.1⟩
  simp only [List.all_eq_true, Bool.not_eq_true']
  intro o ho; simpa using List.any_eq_false.mp this.2 o ho

end CR.Gm

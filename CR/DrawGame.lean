import CR.GameTurnLoop
/-!
# 121 Drawing cards on the real Game (GameTurnLoop.drawG)

* 121.1  a draw puts the top card of the player's library into their hand: one card leaves the
         library, as one zone event library -> hand
* 121.2  drawing n cards = n single draws (`drawsG`), each one card
* 121.4 / 704.5b  attempting to draw from an empty library: no card moves, no event, the player is
         marked (drewEmpty) and loses at the next state-based action check
* 121.2 with 121.4: drawing n from a library of l cards draws min(n, l) cards and marks the player
  exactly when n > l (the general form of DrawLose.agree, here on the real Game)
-/
namespace CR.DrawG
open CR CR.Gm

def libCount (g : Game) (ap : Nat) : Nat := (g.objs.filter (isLib ap)).length

/-- seat pl's attempted-to-draw-from-empty mark -/
def drew (g : Game) (pl : Nat) : Bool := (g.pls[pl]?.map (·.drewEmpty)).getD false

theorem drawL_lib (ap f : Nat) : ∀ (l : List GO) r, drawL ap f l = some r →
    (r.1.filter (isLib ap)).length + 1 = (l.filter (isLib ap)).length
  | [], _, h => by simp [drawL] at h
  | o :: os, r, h => by
    unfold drawL at h
    split at h
    · rename_i hl
      cases h
      simp only [List.filter_cons, hl, ite_true, List.length_cons]; simp [isLib]
    · rename_i hl
      cases hd : drawL ap f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        have := drawL_lib ap f os r' hd
        simp only [List.filter_cons, hl]; simpa using this

theorem drawL_none_iff (ap f : Nat) (l : List GO) :
    drawL ap f l = none ↔ (l.filter (isLib ap)).length = 0 := by
  constructor
  · intro h
    have := drawL_none ap f l h
    simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro o ho; simp [this o ho]
  · intro h
    cases hd : drawL ap f l with
    | none => rfl
    | some r => have := drawL_lib ap f l r hd; omega

/-- 121.1: a draw from a non-empty library: one card fewer in it, one new object, one
library -> hand zone event -/
theorem draw_one (ap : Nat) (g : Game) (h : 0 < libCount g ap) :
    libCount (drawG ap g) ap + 1 = libCount g ap ∧ (drawG ap g).fresh = g.fresh + 1 ∧
    ∃ old, (drawG ap g).evs = g.evs ++ [.zone old g.fresh .library .hand, drawEv ap] := by   -- R36: then the draw event (121.1, GAPS 345)
  unfold drawG
  cases hd : drawL ap g.fresh g.objs with
  | none => have := (drawL_none_iff ap g.fresh g.objs).mp hd; unfold libCount at h; omega
  | some r =>
    obtain ⟨old, he⟩ := drawL_event ap g.fresh g.objs r hd
    exact ⟨drawL_lib ap g.fresh g.objs r hd, rfl, old, by simp [drawEvG, he]⟩

/-- 121.4 / 704.5b: a draw from an empty library moves nothing, makes no event, and marks the
player -/
theorem draw_empty (ap : Nat) (g : Game) (h : libCount g ap = 0) (hp : ap < g.pls.length) :
    (drawG ap g).objs = g.objs ∧ (drawG ap g).evs = g.evs ∧ (drawG ap g).fresh = g.fresh ∧
    drew (drawG ap g) ap = true := by
  have hd : drawL ap g.fresh g.objs = none := (drawL_none_iff ap g.fresh g.objs).mpr h
  unfold drawG; rw [hd]
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [drew, List.getElem?_modify, List.getElem?_eq_getElem hp]

/-- a draw never clears a mark, and marks no other player -/
theorem draw_drew_mono (ap pl : Nat) (g : Game) (h : drew g pl = true) : drew (drawG ap g) pl = true := by
  unfold drawG
  split
  · simp only [drew, List.getElem?_modify] at h ⊢
    by_cases e : ap = pl
    · subst e; cases hq : g.pls[ap]? <;> simp_all
    · simp [e]; exact h
  · exact h

theorem draw_drew_other (ap pl : Nat) (g : Game) (hq : pl ≠ ap) : drew (drawG ap g) pl = drew g pl := by
  unfold drawG
  split
  · simp [drew, List.getElem?_modify, Ne.symm hq]
  · rfl

theorem draw_pls_length (ap : Nat) (g : Game) : (drawG ap g).pls.length = g.pls.length := by
  unfold drawG; split <;> simp [drawEvG]

/-- 121.2: drawing n cards is n single draws -/
def drawsG (ap : Nat) : Nat → Game → Game
  | 0, g => g
  | n + 1, g => drawsG ap n (drawG ap g)

/-- 121.2 + 121.4: n draws from a library of l cards leave max(l - n, 0) cards and mark the
player exactly when n > l (a player already marked stays marked) -/
theorem draws_count (ap : Nat) (hp : ∀ g : Game, ap < g.pls.length → ap < (drawG ap g).pls.length) :
    ∀ (n : Nat) (g : Game), ap < g.pls.length →
    libCount (drawsG ap n g) ap = libCount g ap - n ∧
    drew (drawsG ap n g) ap = (drew g ap || decide (libCount g ap < n))
  | 0, g, _ => by simp [drawsG]
  | n + 1, g, h => by
    have ih := draws_count ap hp n (drawG ap g) (hp g h)
    simp only [drawsG]
    by_cases hl : 0 < libCount g ap
    · obtain ⟨h1, -, -⟩ := draw_one ap g hl
      have hd : drew (drawG ap g) ap = drew g ap := by
        unfold drawG
        cases hd : drawL ap g.fresh g.objs with
        | none => have := (drawL_none_iff ap g.fresh g.objs).mp hd; unfold libCount at hl; omega
        | some r => rfl
      rw [ih.1, ih.2, hd]
      refine ⟨by omega, ?_⟩
      congr 1; simp only [decide_eq_decide]; omega
    · have h0 : libCount g ap = 0 := by omega
      obtain ⟨ho, -, -, hm⟩ := draw_empty ap g h0 h
      have hl' : libCount (drawG ap g) ap = 0 := by unfold libCount at h0 ⊢; rw [ho]; exact h0
      rw [ih.1, ih.2, hm, hl', h0]
      simp

/-- the same with the length side condition discharged -/
theorem draws (ap n : Nat) (g : Game) (h : ap < g.pls.length) :
    libCount (drawsG ap n g) ap = libCount g ap - n ∧
    drew (drawsG ap n g) ap = (drew g ap || decide (libCount g ap < n)) :=
  draws_count ap (fun g hg => by rw [draw_pls_length]; exact hg) n g h

/-- drawing no more than the library holds never marks the player (121.2: all draws succeed) -/
theorem draws_safe (ap n : Nat) (g : Game) (h : ap < g.pls.length) (hn : n ≤ libCount g ap)
    (hm : drew g ap = false) : drew (drawsG ap n g) ap = false := by
  rw [(draws ap n g h).2, hm]; simp; omega

end CR.DrawG

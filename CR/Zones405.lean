import CR.GameValidAllP3
/-!
# 401-402, 405.6: libraries, hands, and what doesn't use the stack, on the real Game (R21)

* 405.6d / 116.2a  playing a land (landC, the loop's FIn.land) is a special action: the stack and
                   the priority holder are unchanged (the land goes straight to the battlefield)
* 405.6g / 104.3a  a concession (concedeG) touches only the players: stack and objects unchanged
* 401.3 / 402.3 / 121.1  the numbers anyone may count: a draw (drawG) takes exactly one card from
                   the drawing player's library (libSize - 1) and puts it in their hand
                   (handSz + 1); with an empty library nothing moves (704.5b flag instead)
-/
namespace CR.Zones405
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 405.6d: the land play doesn't use the stack and keeps the priority holder -/
theorem land_no_stack (R : Rules) (c : CS) (pl i : Nat) :
    (landC R c pl i).ps.s.stack = c.ps.s.stack ∧ (landC R c pl i).ps.holder = c.ps.holder := by
  unfold landC; split
  · exact ⟨rfl, rfl⟩
  · rename_i o ho
    by_cases h1 : R.isLand o.p.name = true <;> by_cases h2 : landDest c.ps.s.g o.p.id o.zone = .battlefield <;> simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false, Bool.false_eq_true] <;> constructor <;> first | rfl | trivial

/-- 405.6g: conceding doesn't use the stack and moves no object -/
theorem concede_no_stack (c : CS) (pl : Nat) :
    (setGame (concedeG c.ps.s.g pl) c).ps.s.stack = c.ps.s.stack ∧
    (setGame (concedeG c.ps.s.g pl) c).ps.s.g.objs = c.ps.s.g.objs := ⟨rfl, rfl⟩

/-- 401.3: the number of cards in player pl's library -/
def libSize (g : Game) (pl : Nat) : Nat := (g.objs.filter (isLib pl)).length

/-- 402.3: the number of cards in player pl's hand -/
def handSz (g : Game) (pl : Nat) : Nat := (g.objs.filter (isZ .hand pl)).length

theorem drawL_lib (ap f : Nat) : ∀ (l : List GO) r, drawL ap f l = some r →
    (r.1.filter (isLib ap)).length + 1 = (l.filter (isLib ap)).length
  | [], _, h => by simp [drawL] at h
  | o :: os, r, h => by
    unfold drawL at h
    split at h
    · rename_i hl; cases h
      simp only [isLib, Bool.and_eq_true, beq_iff_eq] at hl
      simp [List.filter_cons, isLib, hl.1, hl.2]
    · rename_i hl
      cases hd : drawL ap f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        simp [List.filter_cons, hl, drawL_lib ap f os r' hd]

theorem drawL_hand (ap f : Nat) : ∀ (l : List GO) r, drawL ap f l = some r →
    (r.1.filter (isZ .hand ap)).length = (l.filter (isZ .hand ap)).length + 1
  | [], _, h => by simp [drawL] at h
  | o :: os, r, h => by
    unfold drawL at h
    split at h
    · rename_i hl; cases h
      simp only [isLib, Bool.and_eq_true, beq_iff_eq] at hl
      simp [List.filter_cons, isZ, holderOf, hl.1, ← hl.2, zctl]
    · rename_i hl
      cases hd : drawL ap f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        by_cases hz : isZ .hand ap o = true <;> simp [List.filter_cons, hz, drawL_hand ap f os r' hd]

/-- 121.1 + 401.3/402.3: a draw from a nonempty library: one card fewer in the library, one more in hand -/
theorem draw_counts (ap : Nat) (g : Game) (h : (drawL ap g.fresh g.objs).isSome) :
    libSize (drawG ap g) ap + 1 = libSize g ap ∧ handSz (drawG ap g) ap = handSz g ap + 1 := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  simp only [libSize, handSz, drawG, hr]
  exact ⟨drawL_lib ap g.fresh g.objs r hr, drawL_hand ap g.fresh g.objs r hr⟩

/-- 121.3/704.5b: drawing from an empty library moves nothing (the player is marked instead) -/
theorem draw_empty (ap : Nat) (g : Game) (h : drawL ap g.fresh g.objs = none) :
    (drawG ap g).objs = g.objs := by
  simp [drawG, h]

end CR.Zones405

import CR.Zones405
import CR.Pregame
/-!
# 402.1 / 103.5 / 401.3: drawing the starting hand moves exactly that many cards (R21)

On the real Game's draw (Gm.drawG): a draw finds a card exactly when the player's library is not
empty (drawL_none_iff), so drawing k cards from a library of at least k cards takes k cards from
the library and puts k into the hand (drawK_counts); Pregame.draw7 is the normal starting hand of
seven (402.1, 103.5).
-/
namespace CR.StartHand
open CR CR.Gm CR.Zones405 CR.Pregame

/-- draw k cards one by one (= Pregame.draw7 at k = 7) -/
def drawK (pl k : Nat) (g : Game) : Game := (List.range k).foldl (fun g _ => drawG pl g) g

theorem drawL_none_iff (ap f : Nat) : ∀ (l : List GO), drawL ap f l = none ↔ l.filter (isLib ap) = []
  | [] => by simp [drawL]
  | o :: os => by
    unfold drawL
    by_cases hl : isLib ap o = true
    · simp [hl]
    · simp only [hl, Bool.false_eq_true, ite_false, List.filter_cons]
      rw [Option.map_eq_none_iff]; exact drawL_none_iff ap f os

/-- a nonempty library always gives a card -/
theorem draw_some (ap : Nat) (g : Game) (h : 0 < libSize g ap) : (drawL ap g.fresh g.objs).isSome := by
  cases hd : drawL ap g.fresh g.objs with
  | some _ => rfl
  | none =>
    have := (drawL_none_iff ap g.fresh g.objs).1 hd
    simp [libSize, this] at h

theorem range_succ_foldl {α} (f : α → Nat → α) (a : α) (k : Nat) :
    (List.range (k + 1)).foldl f a = f ((List.range k).foldl f a) k := by
  rw [List.range_succ, List.foldl_append]; rfl

/-- 402.1/103.5: drawing k cards from a library of at least k: k fewer in the library, k more in hand -/
theorem drawK_counts (pl : Nat) : ∀ (k : Nat) (g : Game), k ≤ libSize g pl →
    libSize (drawK pl k g) pl + k = libSize g pl ∧ handSz (drawK pl k g) pl = handSz g pl + k
  | 0, g, _ => by simp [drawK]
  | k + 1, g, h => by
    have ih := drawK_counts pl k g (by omega)
    have hs : 0 < libSize (drawK pl k g) pl := by omega
    have d := draw_counts pl (drawK pl k g) (draw_some pl _ hs)
    have e : drawK pl (k + 1) g = drawG pl (drawK pl k g) := by
      simp only [drawK]; rw [range_succ_foldl]
    rw [e]; omega

/-- 402.1: the normal opening draw of seven is drawK 7 -/
theorem draw7_eq (pl : Nat) (g : Game) : draw7 pl g = drawK pl 7 g := rfl

/-- 402.1/103.5: a player with at least seven library cards draws a starting hand of exactly seven -/
theorem opening_seven (pl : Nat) (g : Game) (h : 7 ≤ libSize g pl) :
    handSz (draw7 pl g) pl = handSz g pl + 7 ∧ libSize (draw7 pl g) pl + 7 = libSize g pl :=
  let r := drawK_counts pl 7 g h; ⟨r.2, r.1⟩

end CR.StartHand

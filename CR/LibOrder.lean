import CR.StartHand
/-!
# 400.5 / 401.2 / 121.1: taking the top card keeps the order of the rest (R21)

400.5: the order of a library (graveyard, stack) can't be changed except when effects or rules
allow it. On the real Game the two "take the first card" operations, Gm.drawL (121.1 draw) and
Gm.firstTo (mill, discard, every EffI.first move), remove exactly the first selected object and
keep every other selected object in the same relative order (the list order is the zone order;
the top of a library is the first library object of that player, GameCards).
-/
namespace CR.LibOrder
open CR CR.Gm

/-- firstTo: if the moved object no longer satisfies the selection (it left the zone), the
selected objects after the move are the old ones minus the first, in the same order -/
theorem firstTo_rest (q : GO → Bool) (z : Zone) (f : Nat)
    (hq : ∀ o : GO, q { o with zone := z, p := ({ o.p with id := f, ctrl := zctl o z, ts := f }).reborn } = false) :
    ∀ (l : List GO) r, firstTo q z f l = some r → r.1.filter q = (l.filter q).tail
  | [], _, h => by simp [firstTo] at h
  | o :: os, r, h => by
    unfold firstTo at h
    split at h
    · rename_i ho; cases h
      rw [List.filter_cons_of_neg (by rw [hq o]; simp), List.filter_cons_of_pos ho]; rfl
    · rename_i ho
      cases hd : firstTo q z f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        simp [List.filter_cons, ho, firstTo_rest q z f hq os r' hd]

/-- 121.1 + 400.5: a draw takes the top card; the rest of that library keeps its order -/
theorem drawL_rest (ap f : Nat) : ∀ (l : List GO) r, drawL ap f l = some r →
    r.1.filter (isLib ap) = (l.filter (isLib ap)).tail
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
        simp [List.filter_cons, hl, drawL_rest ap f os r' hd]

/-- 400.5 for a mill (library -> graveyard): the rest of the library keeps its order -/
theorem mill_one_rest (pl f : Nat) (l : List GO) r (h : firstTo (isZ .library pl) .graveyard f l = some r) :
    r.1.filter (isZ .library pl) = (l.filter (isZ .library pl)).tail :=
  firstTo_rest _ _ _ (fun o => by simp [isZ]) l r h

/-- 400.5: a draw on the Game: the drawing player's library loses its top card, nothing else moves in it -/
theorem drawG_rest (ap : Nat) (g : Game) :
    (drawG ap g).objs.filter (isLib ap) = (g.objs.filter (isLib ap)).tail ∨
      ((drawG ap g).objs = g.objs ∧ g.objs.filter (isLib ap) = []) := by
  unfold drawG
  cases hd : drawL ap g.fresh g.objs with
  | some r => left; exact drawL_rest ap g.fresh g.objs r hd
  | none =>
    right; refine ⟨rfl, ?_⟩
    exact (CR.StartHand.drawL_none_iff ap g.fresh g.objs).1 hd

end CR.LibOrder

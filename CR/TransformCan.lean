import CR.TransformFace
/-!
# 701.27d/e, 701.28d/e, 701.27h: when "transform"/"convert" does nothing, and "transformed permanent" (R37) — a LEAF

On the loop's transform effect `TransformFace.transformF can face i`, the `can` argument is where these rules live. `canTF dfc face isIS`:
* card data `dfc nm` (the card / token is double-faced, 701.27a/712.1), `face nm back?` (TransformFace's face
  data) and `isIS f` (that face is an instant or sorcery face)
* the object must be a double-faced one (701.27d / 701.28d) and the face it would turn to must not be an
  instant or sorcery face (701.27e / 701.28e); a face with no data is taken as not instant/sorcery
  (OWN CALL HOLES R37-1: card data decides; no data = a permanent face)

Theorems: not_dfc / to_instant (nothing happens), turns (otherwise it turns over and applies the new face),
and 701.27h: `transformed g i` = on the battlefield back face up; a front-face-up DFC permanent that
transforms is a transformed permanent afterwards (becomes_transformed), and one turned back to its
front face is not (front_not_transformed).
-/
namespace CR.TransformCan
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.TransformLoop CR.TransformFace

/-- the face object i would turn to: the other one -/
def nextFace (face : Nat → Bool → Option FaceC) (g : Game) (i : Nat) : Option FaceC :=
  match nameOf g i with
  | some nm => face nm (!backUp g i)
  | none => none

/-- 701.27d/e, 701.28d/e: i can be transformed/converted -/
def canTF (dfc : Nat → Bool) (face : Nat → Bool → Option FaceC) (isIS : FaceC → Bool) (g : Game) (i : Nat) : Bool :=
  match nameOf g i with
  | some nm => dfc nm && !((nextFace face g i).map isIS).getD false
  | none => false

/-- THEOREM (701.27d, 701.28d): a permanent that is not double-faced: nothing happens -/
theorem not_dfc (dfc face isIS) (g : Game) (i nm : Nat) (hn : nameOf g i = some nm) (hd : dfc nm = false) :
    (transformF (canTF dfc face isIS) face i).run g = g := by
  apply tfF_cant; simp [canTF, hn, hd]

/-- THEOREM (701.27e, 701.28e): the face it would turn to is an instant or sorcery face: nothing happens -/
theorem to_instant (dfc face isIS) (g : Game) (i : Nat) (f : FaceC) (hf : nextFace face g i = some f) (hi : isIS f = true) :
    (transformF (canTF dfc face isIS) face i).run g = g := by
  apply tfF_cant
  unfold canTF; split
  · simp [hf, hi]
  · rfl

/-- THEOREM (701.27a): otherwise it turns over and the new face is applied immediately (712.8, 613.7g) -/
theorem turns (dfc face isIS) (g : Game) (i nm : Nat) (hn : nameOf g i = some nm) (hd : dfc nm = true)
    (hi : ∀ f, nextFace face g i = some f → isIS f = false) (hu : faceTurnPermitted g i = true) (bound : dayNightTransformLocked g i = false) :
    ((transformF (canTF dfc face isIS) face i).run g).tback = (turnOverG true g i).tback ∧
    ((transformF (canTF dfc face isIS) face i).run g).tfq = g.tfq.filter (·.1 != i) := by
  have hc : canTF dfc face isIS g i = true := by
    unfold canTF; rw [hn]; simp only [hd, Bool.true_and, Bool.not_eq_true']
    cases h : nextFace face g i with
    | none => rfl
    | some f => simp [hi f h]
  exact ⟨by simp [tfF_tback, canTurnOver, hc, hu, bound], tfF_consumed _ face i g hc hu bound⟩

/-- 701.27h: a transformed permanent = a double-faced permanent on the battlefield with its back face up -/
def transformed (g : Game) (o : GO) : Bool := onBf o && backUp g o.p.id

theorem backUp_turn (g : Game) (i : Nat) : backUp (turnOverG true g i) i = !backUp g i := by
  unfold turnOverG backUp
  by_cases h : g.tback.any (·.1 == i) = true
  · simp [h, List.any_filter]
  · simp only [Bool.not_eq_true] at h; simp [h]

/-- THEOREM (701.27h): a front-face-up permanent on the battlefield that transforms is a transformed permanent -/
theorem becomes_transformed (dfc face isIS) (g : Game) (o : GO) (nm : Nat) (hb : onBf o = true)
    (hn : nameOf g o.p.id = some nm) (hd : dfc nm = true) (hi : ∀ f, nextFace face g o.p.id = some f → isIS f = false)
    (hu : faceTurnPermitted g o.p.id = true) (bound : dayNightTransformLocked g o.p.id = false) (hf : backUp g o.p.id = false) :
    transformed ((transformF (canTF dfc face isIS) face o.p.id).run g) o = true := by
  have t := (turns dfc face isIS g o.p.id nm hn hd hi hu bound).1
  unfold transformed; rw [hb, Bool.true_and]
  unfold backUp at *; rw [t]
  have := backUp_turn g o.p.id; unfold backUp at this; rw [this, hf]; rfl

/-- THEOREM (701.27h): turned back to its front face it is not a transformed permanent, whatever it was before -/
theorem front_not_transformed (dfc face isIS) (g : Game) (o : GO) (nm : Nat)
    (hn : nameOf g o.p.id = some nm) (hd : dfc nm = true) (hi : ∀ f, nextFace face g o.p.id = some f → isIS f = false)
    (hu : faceTurnPermitted g o.p.id = true) (bound : dayNightTransformLocked g o.p.id = false) (hf : backUp g o.p.id = true) :
    transformed ((transformF (canTF dfc face isIS) face o.p.id).run g) o = false := by
  have t := (turns dfc face isIS g o.p.id nm hn hd hi hu bound).1
  unfold transformed
  have := backUp_turn g o.p.id; unfold backUp at this t ⊢; rw [t, this]; unfold backUp at hf; simp [hf]

end CR.TransformCan

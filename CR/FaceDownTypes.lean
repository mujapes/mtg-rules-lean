import CR.FaceDownLayers
/-!
# 708.2a / 613.1d: layer 4 reads the face-down profile (R24, GAPS 315)

`tyG` (LayerType) starts layer 4 from the printed types (`start base o`). `tyFD` starts it from the
face-down profile when the object is recorded in `Game.down`: 708.2a "a 2/2 face-down creature with
no text, no name, no subtypes": its only card type is creature, no subtypes. Type-changing effects
still apply on top (613.2b: the profile is the copiable values; layer 4 effects come after), in
timestamp order. Nothing face down: exactly `tyG`. `wgFDT` is a game whose layer 4 AND layer 7
read the face-down record (FaceDownLayers.ptFD).

* 708.2a  face down: creature, no other types, no subtypes (fd_ty_base)
* 613.1d  type-changing effects still apply to it (fd_ty_effects)
* 708.8   turned face up: printed types again (fd_ty_up)
* nothing face down: the old rule (fd_ty_none)
-/
namespace CR.FaceDownTypes
open CR CR.Gm CR.FaceDownLayers

/-- 708.2a: the profile's types: creature only, no subtypes -/
def fdTy : TyV := ⟨2 ^ SB.CT.creature, true, []⟩

/-- 708.2a + 613.1d: layer 4 with the face-down profile as its start -/
def tyFD (base : Nat → TyV) : Game → GO → TyV := fun g o =>
  match downOf g o.p.id with
  | some _ => (g.teffs.map teOf).foldl (fun cur e => if e.id = o.p.id then applyT e cur else cur) fdTy
  | none => tyG base g o

theorem tyFD_stable (typeOf) (base) (pt : Game → GO → Nat × Int) : TyStable typeOf (tyFD base) pt := by
  intro g o
  have hd : downOf (lay typeOf (tyFD base) pt g) o.p.id = downOf g o.p.id := rfl
  simp only [tyFD, layo_id, hd]
  split
  · rfl
  · exact tyG_lay typeOf (tyFD base) base pt g o

/-- a game whose layers 4 and 7 read the face-down record -/
def wgFDT (tf : Nat → Option Nat) (base : Nat → TyV) (s : WG) : WG :=
  { s with pt := ptFD, ptIdem := ptFD_idem, tyOf := tf, ty := tyFD base, tyS := tyFD_stable tf base ptFD }

/-- 708.2a: face down with no type-changing effect on it: a creature, no other type, no subtypes,
whatever the printed card -/
theorem fd_ty_base (base) (g : Game) (o : GO) (prof) (hd : downOf g o.p.id = some prof)
    (he : ∀ t ∈ g.teffs, t.1 ≠ o.p.id) : tyFD base g o = fdTy := by
  simp only [tyFD, hd]
  suffices ∀ (l : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool))) (cur : TyV),
      (∀ t ∈ l, t.1 ≠ o.p.id) → (l.map teOf).foldl (fun cur e => if e.id = o.p.id then applyT e cur else cur) cur = cur from
    this _ _ he
  intro l; induction l with
  | nil => intro cur _; rfl
  | cons t ts ih =>
    intro cur h
    simp only [List.map_cons, List.foldl_cons]
    have : (teOf t).id ≠ o.p.id := h t (List.mem_cons_self ..)
    rw [if_neg this]; exact ih cur (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- 708.2a: no subtypes and the creature bit, so in particular no name-derived types -/
theorem fd_ty_creature (base) (g : Game) (o : GO) (prof) (hd : downOf g o.p.id = some prof)
    (he : ∀ t ∈ g.teffs, t.1 ≠ o.p.id) :
    (tyFD base g o).cre = true ∧ (tyFD base g o).subs = [] ∧ (tyFD base g o).ctype = 2 ^ SB.CT.creature := by
  rw [fd_ty_base base g o prof hd he]; exact ⟨rfl, rfl, rfl⟩

/-- 613.1d/613.2b: a later "becomes [type]" effect applies to a face-down permanent too -/
theorem fd_ty_effects (base) (g : Game) (o : GO) (prof) (hd : downOf g o.p.id = some prof)
    (t : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) (ht : t.1 = o.p.id) :
    tyFD base { g with teffs := g.teffs ++ [t] } o = applyT (teOf t) (tyFD base g o) := by
  have hd' : downOf { g with teffs := g.teffs ++ [t] } o.p.id = some prof := hd
  simp only [tyFD, hd', hd, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]
  exact if_pos ht

/-- nothing face down: layer 4 is exactly the printed-types rule -/
theorem fd_ty_none (base) (g : Game) (o : GO) (hd : downOf g o.p.id = none) : tyFD base g o = tyG base g o := by
  simp [tyFD, hd]

/-- 708.8: turned face up, its printed types are its base again -/
theorem fd_ty_up (base) (g : Game) (o : GO) : tyFD base (turnUp g o.p.id) o = tyG base (turnUp g o.p.id) o := by
  apply fd_ty_none
  simp [downOf, turnUp, List.find?_filter]

/-- the profile is read per object: another object's face-down record changes nothing -/
theorem fd_ty_other (base) (g : Game) (o : GO) (i : Nat) (prof) (hi : i ≠ o.p.id) (hd : downOf g o.p.id = none) :
    tyFD base (turnDown g i prof) o = tyG base (turnDown g i prof) o := by
  apply fd_ty_none
  unfold turnDown; split
  · exact hd
  · simp only [downOf, List.find?_cons]
    have : (i == o.p.id) = false := by simp [hi]
    rw [this]; exact hd

end CR.FaceDownTypes

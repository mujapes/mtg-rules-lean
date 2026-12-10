import CR.PTRuntime
import CR.FaceDown
/-!
# 708.2a / 613.2b: the layer system reads the face-down profile (R23, GAPS 315b)

The loop's P/T rule is the window state's `pt` field (`setPT pt` refreshes every object before the
checks that read P/T, 611.3a). `ptFD` is the runtime rule of PTRuntime (`ptG`: latest 613.4b
P/T-setting effect, else the object's own values) with the face-down record in between: an object
recorded in `Game.down` has its profile as its base P/T (708.2a: the face-down values are its
copiable values, 613.2b, so later layer-7b effects still apply on top). It reads no stored P/T of
any object, so it can be the game's P/T rule (`wgFD`; refreshing twice = once).

* 708.2a  a face-down permanent is a 2/2 (or its profile), whatever the printed card (fd_profile)
* 613.2b/613.4b  effects that set P/T still apply to it, latest wins (fd_set_wins)
* 708.8   turned face up, it has its own values again (fd_up)
* nothing face down: exactly the old runtime rule (fd_none)
-/
namespace CR.FaceDownLayers
open CR CR.Gm CR.PTRuntime CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- 708.2a/613.2b + 613.4b: P/T with the face-down profile as base -/
def ptFD : Game → GO → Nat × Int := fun g o =>
  match lastSet g o.p.id with
  | some v => (v.1.toNat, v.2)
  | none =>
    match downOf g o.p.id with
    | some prof => (prof.1.1.toNat, prof.1.2)
    | none => ptCre g o

theorem downOf_setPT (pt) (g : Game) (i : Nat) : downOf (setPT pt g) i = downOf g i := rfl

theorem ptFD_idem (g : Game) : setPT ptFD (setPT ptFD g) = setPT ptFD g := by
  simp only [setPT, List.map_map]; congr 1
  apply List.map_congr_left; intro o _
  simp only [Function.comp, upd, ptFD]
  have e : lastSet { g with objs := List.map (upd ptFD g) g.objs } o.p.id = lastSet g o.p.id := rfl
  have e2 : downOf { g with objs := List.map (upd ptFD g) g.objs } o.p.id = downOf g o.p.id := rfl
  rw [e, e2]; split
  · rfl
  · split
    · rfl
    · simp only [ptCre]; split <;> simp_all

/-- a game whose P/T rule reads the face-down record -/
def wgFD (tf : Nat → Option Nat) (base : Nat → TyV) (s : WG) : WG :=
  { s with pt := ptFD, ptIdem := ptFD_idem, tyOf := tf, ty := tyG base, tyS := tyG_stable tf base ptFD }

/-- 708.2a: a face-down object with no P/T-setting effect on it has its profile's P/T -/
theorem fd_profile (g : Game) (o : GO) (prof : (Int × Int) × Nat)
    (hd : downOf g o.p.id = some prof) (hl : lastSet g o.p.id = none) :
    ptFD g o = (prof.1.1.toNat, prof.1.2) := by simp [ptFD, hd, hl]

/-- 708.2a with the default profile: a 2/2 whatever the card's printed values -/
theorem fd_22 (g : Game) (o o' : GO) (hid : o'.p.id = o.p.id) (hd : downOf g o.p.id = some ((2, 2), 0))
    (hl : lastSet g o.p.id = none) : ptFD g o = (2, 2) ∧ ptFD g o' = ptFD g o := by
  refine ⟨by simp [ptFD, hd, hl], ?_⟩; simp [ptFD, hid, hd, hl]

/-- 613.2b/613.4b: a P/T-setting effect applies to a face-down permanent too (latest wins) -/
theorem fd_set_wins (g : Game) (o : GO) (v : Int × Int) (hl : lastSet g o.p.id = some v) :
    ptFD g o = (v.1.toNat, v.2) := by simp [ptFD, hl]

/-- nothing face down: the face-down rule is the runtime rule of PTRuntime -/
theorem fd_none (g : Game) (o : GO) (hd : downOf g o.p.id = none) : ptFD g o = ptG g o := by
  unfold ptFD ptG; cases lastSet g o.p.id <;> simp [hd]

/-- 708.8: turned face up, the permanent's P/T come from its own values again -/
theorem fd_up (g : Game) (o : GO) : ptFD (turnUp g o.p.id) o = ptG (turnUp g o.p.id) o := by
  apply fd_none
  simp only [downOf, turnUp, Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter]
  intro x hx; have := hx.2; simp at this ⊢; exact this

/-- turning a permanent face up leaves every other object's P/T as they were -/
theorem fd_up_other (g : Game) (o : GO) (i : Nat) (h : o.p.id ≠ i) : ptFD (turnUp g i) o = ptFD g o := by
  have e : downOf (turnUp g i) o.p.id = downOf g o.p.id := by
    have := up_other (fun _ => (0, 0)) g i o.p.id h
    unfold downOf; unfold turnUp; unfold downOf at *
    have key : ∀ l : List (Nat × (Int × Int) × Nat),
        (l.filter (·.1 != i)).find? (·.1 == o.p.id) = l.find? (·.1 == o.p.id) := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        by_cases hx : x.1 = o.p.id
        · have : x.1 ≠ i := by omega
          simp [List.filter_cons, List.find?_cons, hx, this, h]
        · have hij' : (i == o.p.id) = false := by simp; omega
          by_cases hi : x.1 = i <;> simp [List.filter_cons, List.find?_cons, hx, hi, ih, hij']
    simp only [key]
  have e2 : lastSet (turnUp g i) o.p.id = lastSet g o.p.id := rfl
  have e3 : ptCre (turnUp g i) o = ptCre g o := rfl
  simp only [ptFD, e, e2, e3]

/-- THEOREM: whole games whose P/T rule reads the face-down record never reach an invalid state -/
theorem fd_game_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (_hpt : s.cc.c.ps.s.pt = ptFD) (is : List FIn) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is s) :=
  no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is

end CR.FaceDownLayers

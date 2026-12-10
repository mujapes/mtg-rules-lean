import CR.TransformLoop
/-!
# 708.2 + 712.8 together: one P/T rule for face-down and transformed permanents (R32, GAPS 331 rest)

FaceDownLayers.ptFD (face-down profile as the base, 708.2a) and TransformLoop.ptTF (back face's P/T
when the back face is up, 712.8) were two alternative P/T rules of the window state. `ptDT` is
both at once, in the order the CR gives: the latest 613.4b P/T-setting effect wins (613.2b: the
face-down values / face values are copiable values under layer 7b); otherwise a face-down permanent
has its profile whatever face of the card is up (708.2a: a face-down permanent has only the
profile's characteristics; a face-down double-faced card has no face up, 712.? read as 708.2a, OWN
CALL HOLES R32-3); otherwise a permanent with its back face up has the back face's P/T (712.8);
otherwise the runtime rule. A LEAF: no existing module changes; it can be the game's P/T rule
(`wgDT`: refreshing twice = once).

Theorems: dt_set_wins, dt_down (face down beats the back face), dt_back, dt_front (= ptTF when not
face down), dt_fd (= ptFD when the front face is up), ptDT_idem.
-/
namespace CR.FaceDownTransformPT
open CR CR.Gm CR.PTRuntime CR.GameValid CR.GameValidStack CR.GameValidAll CR.FaceDownLayers CR.TransformLoop

def ptDT (back : Nat → Option (Int × Int)) : Game → GO → Nat × Int := fun g o =>
  match lastSet g o.p.id with
  | some v => (v.1.toNat, v.2)
  | none =>
    match downOf g o.p.id with
    | some prof => (prof.1.1.toNat, prof.1.2)
    | none =>
      if backUp g o.p.id then
        match back o.p.name with
        | some b => (b.1.toNat, b.2)
        | none => ptCre g o
      else ptCre g o

/-- THEOREM (613.4b/613.2b): a P/T-setting effect wins over profile and face -/
theorem dt_set_wins (back) (g : Game) (o : GO) (v : Int × Int) (hl : lastSet g o.p.id = some v) :
    ptDT back g o = (v.1.toNat, v.2) := by simp [ptDT, hl]

/-- THEOREM (708.2a): face down, the profile's P/T, even with the back face recorded up -/
theorem dt_down (back) (g : Game) (o : GO) (prof : (Int × Int) × Nat) (hl : lastSet g o.p.id = none)
    (hd : downOf g o.p.id = some prof) : ptDT back g o = (prof.1.1.toNat, prof.1.2) := by
  simp [ptDT, hl, hd]

/-- THEOREM (712.8): face up with the back face up: the back face's P/T -/
theorem dt_back (back) (g : Game) (o : GO) (b : Int × Int) (hl : lastSet g o.p.id = none)
    (hd : downOf g o.p.id = none) (hb : backUp g o.p.id = true) (hn : back o.p.name = some b) :
    ptDT back g o = (b.1.toNat, b.2) := by simp [ptDT, hl, hd, hb, hn]

/-- THEOREM: not face down, the rule is exactly the transform rule -/
theorem dt_front (back) (g : Game) (o : GO) (hd : downOf g o.p.id = none) : ptDT back g o = ptTF back g o := by
  unfold ptDT ptTF; cases lastSet g o.p.id <;> simp [hd] <;> rfl

/-- THEOREM: front face up (or no back face recorded), the rule is exactly the face-down rule -/
theorem dt_fd (back) (g : Game) (o : GO) (hb : backUp g o.p.id = false) : ptDT back g o = ptFD g o := by
  unfold ptDT ptFD; cases lastSet g o.p.id <;> cases downOf g o.p.id <;> simp [hb]

theorem ptDT_idem (back) (g : Game) : setPT (ptDT back) (setPT (ptDT back) g) = setPT (ptDT back) g := by
  simp only [setPT, List.map_map]; congr 1
  apply List.map_congr_left; intro o _
  simp only [Function.comp, upd, ptDT]
  have e : lastSet { g with objs := List.map (upd (ptDT back) g) g.objs } o.p.id = lastSet g o.p.id := rfl
  have e2 : downOf { g with objs := List.map (upd (ptDT back) g) g.objs } o.p.id = downOf g o.p.id := rfl
  have e3 : backUp { g with objs := List.map (upd (ptDT back) g) g.objs } o.p.id = backUp g o.p.id := rfl
  simp only [e, e2, e3]; split
  · rfl
  · split
    · rfl
    · split
      · split
        · rfl
        · simp only [ptCre]; split <;> simp_all
      · simp only [ptCre]; split <;> simp_all

/-- a game whose P/T rule reads both the face-down record and the face up (the loop runs on it as on wgFD) -/
def wgDT (back : Nat → Option (Int × Int)) (tf : Nat → Option Nat) (base : Nat → TyV) (s : WG) : WG :=
  { s with pt := ptDT back, ptIdem := ptDT_idem back, tyOf := tf, ty := tyG base, tyS := tyG_stable tf base (ptDT back) }

end CR.FaceDownTransformPT

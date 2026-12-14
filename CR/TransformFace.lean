import CR.TransformLoop
import CR.GameValidAllP5
/-!
# 712.8 the up face as the layer bases, 613.7f a new timestamp on transform (R31, GAPS 331)

R31 hub: `Game.tfq` (id, face data) is a request list a resolving effect writes (bookkeeping, no core
edit); the loop's resolution (GameValidStackP4.effF -> sxoRun -> tfApply) carries it out right after
the effect and clears it: a permanent on the battlefield in the list gets the timestamp g.fresh
(613.7f: turned over = new timestamp, as attaching 613.7e) and, when card data gives the face, that
face's keyword bits, parameterised keywords, colour and printed types as its base values (712.8):
kw6 (layer 6), kwP6, colNow (layer 5) and the layer-4 base (Perm.tyP) all read them from then on,
with every later effect on top in timestamp order.

`transformF can face i` = TransformLoop.transformE (Game.tback) + the request for the face now up.

Theorems:
* tfF_tback: the up-face record is exactly TransformLoop's (701.27a/701.28a)
* tfF_req / tfF_cant: the request names i with the face now up; nothing if it can't transform
* tfApply_ts: 613.7f the permanent gets the new timestamp
* tfApply_face: 712.8 its keyword bits / colour / printed types become the face's (keyword
  counters and the status bits stay)
* tfApply_other: other objects are unchanged; tfApply_objs_ids: same objects, ids, zones (701.27c)
* colNow_face: layer 5 reads the face's colour as the base
-/
namespace CR.TransformFace
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.TransformLoop

/-- the name of object i (card data is keyed by name) -/
def nameOf (g : Game) (i : Nat) : Option Nat := (g.objs.find? (·.p.id == i)).map (·.p.name)

/-- the face up after turning i over: card data `face nm back?` -/
def upFace (face : Nat → Bool → Option FaceC) (g : Game) (i : Nat) : Option FaceC :=
  match nameOf g i with
  | some nm => face nm (backUp g i)
  | none => none

def tfG (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC) (i : Nat) (g : Game) : Game :=
  if canTurnOver can g i then
    { turnOverG true g i with tfq := (turnOverG true g i).tfq ++ [(i, upFace face (turnOverG true g i) i)] }
  else g

theorem tfG_book (can face i) : BookOnly (tfG can face i) := by
  intro g; unfold tfG; split
  · unfold turnOverG; simp only [Bool.not_true, Bool.false_eq_true, ite_false]; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 701.27a/701.28a + 712.8/613.7f: transform (or convert) permanent i on the loop -/
def transformF (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC) (i : Nat) : EffI :=
  .book (tfG can face i) (tfG_book can face i)

/-- THEOREM: the up-face record is the one TransformLoop keeps (front <-> back) -/
theorem tfF_tback (can face i) (g : Game) : ((transformF can face i).run g).tback = (turnOverG (canTurnOver can g i) g i).tback := by
  show (tfG can face i g).tback = _
  unfold tfG; split
  · rename_i h; rw [h]
  · rename_i h; simp [turnOverG, h]

/-- THEOREM (613.7f request): a permanent that transforms is requested with the face now up -/
theorem tfF_req (can face i) (g : Game) (h : can g i = true) (hu : downNow g i = false) :
    ((transformF can face i).run g).tfq = g.tfq ++ [(i, upFace face (turnOverG true g i) i)] := by
  show (tfG can face i g).tfq = _
  simp only [tfG, canTurnOver, h, hu, Bool.not_false, Bool.and_self, ite_true]
  unfold turnOverG; simp only [Bool.not_true, Bool.false_eq_true, ite_false]; split <;> rfl

/-- THEOREM (701.27d): one that can't transform: nothing at all -/
theorem tfF_cant (can face i) (g : Game) (h : can g i = false) : (transformF can face i).run g = g := by
  show tfG can face i g = g
  simp [tfG, canTurnOver, h]

theorem tfF_face_down (can face i) (g : Game) (hd : downNow g i = true) :
    (transformF can face i).run g = g := by
  change tfG can face i g = g
  simp [tfG, canTurnOver, hd]

/-- THEOREM (701.27c): the loop's application keeps every object, id and zone -/
theorem tfApply_objs_ids (g : Game) :
    (tfApply g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [tfApply, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (tfO_pure g o).1, (tfO_pure g o).2.1]

/-- THEOREM (613.7f): a permanent on the battlefield whose first request is e gets timestamp g.fresh -/
theorem tfApply_ts (g : Game) (o : GO) (e : Nat × Option FaceC) (hb : onBf o = true)
    (he : g.tfq.find? (·.1 == o.p.id) = some e) : (tfO g o).p.ts = g.fresh := by
  unfold tfO; rw [if_pos hb, he]; obtain ⟨i, f⟩ := e; cases f <;> rfl

/-- THEOREM (712.8): with face data f, its base keyword bits are f's (with keyword counters and the
status bits), its parameterised keywords, colour and printed types are f's -/
theorem tfApply_face (g : Game) (o : GO) (i : Nat) (f : FaceC) (hb : onBf o = true)
    (he : g.tfq.find? (·.1 == o.p.id) = some (i, some f)) :
    (tfO g o).p.kw = f.kw ||| o.p.kwc ||| (o.p.kw &&& faceKeep) ∧ (tfO g o).p.kwp = f.kwp ∧
    (tfO g o).p.color = f.color ∧ (tfO g o).p.tyP = f.tyP := by
  unfold tfO; rw [if_pos hb, he]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- THEOREM: objects with no request (or off the battlefield) are unchanged -/
theorem tfApply_other (g : Game) (o : GO) (h : g.tfq.find? (·.1 == o.p.id) = none ∨ onBf o = false) :
    tfO g o = o := by
  unfold tfO; rcases h with h | h
  · split
    · rw [h]
    · rfl
  · rw [if_neg (by simp [h])]

/-- THEOREM (712.8 + 613.1e): layer 5 starts from the face's colour; colour effects apply on top -/
theorem colNow_face (g g' : Game) (o : GO) (i : Nat) (f : FaceC) (hb : onBf o = true)
    (he : g.tfq.find? (·.1 == o.p.id) = some (i, some f)) (hs : lsAll g' 5 .color = []) (hl : l1Hit g' o.p.id = false) :
    colNow g' (tfO g o).p = g'.ceffs.foldl (fun c e => if e.1 == o.p.id then (if e.2.1 then e.2.2.1 else c ||| e.2.2.1) else c) f.color := by
  have hf := tfApply_face g o i f hb he
  have hid : (tfO g o).p.id = o.p.id := (tfO_pure g o).1
  rw [colNow_old g' _ hs, l1_plain g' _ (by rw [hid]; exact hl)]; unfold colOld; rw [hf.2.2.1, hid]

/-- the request list is cleared by the application -/
theorem tfApply_clears (g : Game) : (tfApply g).tfq = [] := rfl

end CR.TransformFace

import CR.DayNightLoop
import CR.TransformFace
/-!
# 712.8d/e and 613.7g for the day/night transforms on the loop (R37, GAPS 347/350)

R37 hub: both day/night transform points of the loop (the untap step's `dnEnter`, 703.4b/702.145c/f, and
the "any time" check `dnFC` after every input, 702.145c/f) run `dnTf`: the back-face record is flipped
(as before) and then the same request + tfApply step as a card-data transform (TransformFace) is run for
the listed permanents, with the face data `RCtx.dnFace` (card data: the face now up, on the board after
the flip). So, for every permanent such a transform turns over:
* 613.7g: it gets a new timestamp (the game's id counter, as 613.7e/f) — dnTf_ts, untap_ts, anytime_ts
* 712.8d/e: with face data f, its keyword bits, parameterised keywords, colour and printed types are
  f's (keyword counters and the status bits kept, HOLES R31-2) — dnTf_face, anytime_face; so after a
  day/night transform the layer-6 keyword bits read the new face (kw6 starts from f.kw), which is what
  GAPS 347 found missing
* a permanent not listed (or off the battlefield) is unchanged — dnTf_other
* ids and zones never change (dnTf_idz, GameValidAllP1), so every loop invariant holds (dnTf_ok)
-/
namespace CR.DayNightFace
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- the request list dnTf hands to tfApply -/
theorem req_find (F : Nat → Option FaceC) : ∀ (l : List Nat) (i : Nat), i ∈ l →
    (l.map (fun j => (j, F j))).find? (·.1 == i) = some (i, F i)
  | [], _, h => by simp at h
  | j :: l, i, h => by
    by_cases hj : j = i
    · subst hj; simp
    · have hl : i ∈ l := by simpa [Ne.symm hj] using h
      have hb : (j == i) = false := by simpa using hj
      simp only [List.map_cons, List.find?_cons, hb]
      exact req_find F l i hl

theorem req_none (F : Nat → Option FaceC) (l : List Nat) (i : Nat) (h : i ∉ l) :
    (l.map (fun j => (j, F j))).find? (·.1 == i) = none := by
  rw [List.find?_eq_none]; intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  simp only [beq_iff_eq]; intro e; exact h (e ▸ hj)

/-- the board the face data is read on (after the flip) -/
abbrev flipped (l : List Nat) (g : Game) : Game := { g with tback := flipT l g.tback }

/-- the game tfApply runs on inside dnTf -/
abbrev reqG (X : RCtx) (l : List Nat) (g : Game) : Game :=
  { flipped l g with tfq := l.map (fun i => (i, X.dnFace (flipped l g) i)) }

theorem dnTf_objs (X : RCtx) (l : List Nat) (g : Game) : (dnTf X l g).objs = g.objs.map (tfO (reqG X l g)) := rfl

/-- THEOREM (613.7g): a permanent the day/night rules transform gets a new timestamp -/
theorem dnTf_ts (X : RCtx) (l : List Nat) (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true) (hl : o.p.id ∈ l) :
    ∃ o' ∈ (dnTf X l g).objs, o'.p.id = o.p.id ∧ o'.zone = o.zone ∧ o'.p.ts = g.fresh := by
  refine ⟨tfO (reqG X l g) o, by rw [dnTf_objs]; exact List.mem_map_of_mem ho, (tfO_pure _ o).1, (tfO_pure _ o).2.1, ?_⟩
  exact TransformFace.tfApply_ts (reqG X l g) o _ hb (req_find _ l o.p.id hl)

/-- THEOREM (712.8d/e): with face data f for it, its base characteristics become f's -/
theorem dnTf_face (X : RCtx) (l : List Nat) (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true) (hl : o.p.id ∈ l)
    (f : FaceC) (hf : X.dnFace (flipped l g) o.p.id = some f) :
    ∃ o' ∈ (dnTf X l g).objs, o'.p.id = o.p.id ∧ o'.p.ts = g.fresh ∧
      o'.p.kw = f.kw ||| o.p.kwc ||| (o.p.kw &&& faceKeep) ∧ o'.p.kwp = f.kwp ∧ o'.p.color = f.color ∧ o'.p.tyP = f.tyP := by
  have he : (reqG X l g).tfq.find? (·.1 == o.p.id) = some (o.p.id, some f) := by
    rw [show (reqG X l g).tfq = l.map (fun i => (i, X.dnFace (flipped l g) i)) from rfl, req_find _ l o.p.id hl, hf]
  refine ⟨tfO (reqG X l g) o, by rw [dnTf_objs]; exact List.mem_map_of_mem ho, (tfO_pure _ o).1,
    TransformFace.tfApply_ts (reqG X l g) o _ hb he, TransformFace.tfApply_face (reqG X l g) o o.p.id f hb he⟩

/-- THEOREM: a permanent the day/night rules do not transform is unchanged -/
theorem dnTf_other (X : RCtx) (l : List Nat) (g : Game) (o : GO) (hl : o.p.id ∉ l) :
    tfO (reqG X l g) o = o :=
  TransformFace.tfApply_other _ o (Or.inl (req_none _ l o.p.id hl))

/-- THEOREM: the back-face record is exactly the flip (712.8, 701.27a) -/
theorem dnTf_tback (X : RCtx) (l : List Nat) (g : Game) : (dnTf X l g).tback = flipT l g.tback := rfl

/-- THEOREM: requests other effects left pending are untouched -/
theorem dnTf_tfq (X : RCtx) (l : List Nat) (g : Game) : (dnTf X l g).tfq = g.tfq := rfl

/-- THEOREM (703.4b, 702.145c/f, 613.7g): entering the untap step, each permanent the day/night of the
turn transforms gets a new timestamp -/
theorem untap_ts (X : RCtx) (p : TurnPos) (g : Game) (h : p.step = .untap) (o : GO) (ho : o ∈ g.objs)
    (hb : onBf o = true) (hl : o.p.id ∈ X.dnFlipL X.dnNow g) :
    ∃ o' ∈ (dnEnter X p g).objs, o'.p.id = o.p.id ∧ o'.zone = o.zone ∧ o'.p.ts = g.fresh := by
  simp only [dnEnter, h, if_true]; exact dnTf_ts X _ g o ho hb hl

/-- THEOREM (702.145c/f "any time", 613.7g): after an input, each permanent the check transforms gets a new timestamp -/
theorem anytime_ts (X : RCtx) (t : FC) (o : GO) (ho : o ∈ t.cc.c.ps.s.g.objs) (hb : onBf o = true)
    (hl : o.p.id ∈ X.dnFlipL (X.dnBecome t.cc.c.ps.s.g t.dn) t.cc.c.ps.s.g) :
    ∃ o' ∈ (dnFC X t).cc.c.ps.s.g.objs, o'.p.id = o.p.id ∧ o'.zone = o.zone ∧ o'.p.ts = t.cc.c.ps.s.g.fresh :=
  dnTf_ts X _ _ o ho hb hl

/-- THEOREM (702.145c/f "any time", 712.8d/e): with face data, the transformed permanent's keyword bits
(the layer-6 base), parameterised keywords, colour and printed types become its new face's -/
theorem anytime_face (X : RCtx) (t : FC) (o : GO) (ho : o ∈ t.cc.c.ps.s.g.objs) (hb : onBf o = true)
    (hl : o.p.id ∈ X.dnFlipL (X.dnBecome t.cc.c.ps.s.g t.dn) t.cc.c.ps.s.g) (f : FaceC)
    (hf : X.dnFace (flipped (X.dnFlipL (X.dnBecome t.cc.c.ps.s.g t.dn) t.cc.c.ps.s.g) t.cc.c.ps.s.g) o.p.id = some f) :
    ∃ o' ∈ (dnFC X t).cc.c.ps.s.g.objs, o'.p.id = o.p.id ∧ o'.p.ts = t.cc.c.ps.s.g.fresh ∧
      o'.p.kw = f.kw ||| o.p.kwc ||| (o.p.kw &&& faceKeep) ∧ o'.p.kwp = f.kwp ∧ o'.p.color = f.color ∧ o'.p.tyP = f.tyP :=
  dnTf_face X _ _ o ho hb hl f hf

end CR.DayNightFace

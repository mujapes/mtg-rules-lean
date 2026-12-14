import CR.PTDepend
import CR.ExtStore
import CR.StickerTrace
/-!
# W1c B1: the layer-7 store the loop reads (613.4a-d, 613.7, 613.8, 611.2c, 514.2)

Resolved spells and abilities create P/T effects at run time: "gets +a/+b" (7c, 613.4c), "has base
power and toughness a/b" (7b, 613.4b), "switch its power and toughness" (7d, 613.4d), doubling and
tripling (701.10, 701.11: a 7c modification by the current power). They are stored as rows of the
extension store under tag 41 (no core structure changes):
  `[object id, kind (0 set both, 1 modify, 2 switch, 3 set power, 4 set toughness), a, b, timestamp, end]`
`end` = -1: no stated end (611.2a); otherwise the Game.cleanups value at creation: the effect lasts
until the next cleanup (514.2: "until end of turn"; GameTurn.cleanupG increments cleanups).

The P/T rule `ptStore base sab` = `PTDepend.ptD` (layers 7a-7d, counters in 7c, 613.6 locking and
613.8 dependency re-evaluated after each application) over the live rows plus the 7b effects of
`Game.pteffs` (type-changing effects with P/T, PTRuntime), read from the CURRENT game. It never reads
stored P/T, so it is a legal `WG.pt` (`ptStore_idem`, `wgStore`): every loop theorem quantified over
the window's P/T rule applies to a game whose P/T rule is this one.

The affected object is fixed when the effect is created (611.2c): the row stores the id.
-/
namespace CR.LayerStore
open CR CR.Gm CR.GameValid CR.PTDepend CR.PTLock CR.PTLayered CR.PTStatic

/-- the store's tag (kernel/notes/ext-tags.md) -/
def tag : Nat := 41

/-- The continuous effect of a store row. A 7b row can set either
characteristic on its own or set both. -/
def effOf (k a b : Int) (ts pos : Nat) : CEff (Int × Int) :=
  if k = 0 then { layer := .ptSet, ts := ts, pos := pos, f := fun _ => (a, b) }
  else if k = 1 then { layer := .ptMod, ts := ts, pos := pos, f := fun pt => (pt.1 + a, pt.2 + b) }
  else if k = 3 then { layer := .ptSet, ts := ts, pos := pos, f := fun pt => (a, pt.2) }
  else if k = 4 then { layer := .ptSet, ts := ts, pos := pos, f := fun pt => (pt.1, b) }
  else { layer := .ptSwitch, ts := ts, pos := pos, f := fun pt => (pt.2, pt.1) }

/-- a row is live while its end has not come: no end, or created since the last cleanup -/
def liveRow (cl : Nat) (st : Int) : Bool := decide (st < 0) || decide (st = (cl : Int))

/-- one row (with its position in the store) as a resolved effect, if live -/
def decode (cl : Nat) : List Int × Nat → Option DEff
  | ([obj, k, a, b, ts, st], pos) =>
    if liveRow cl st then some { obj := obj.toNat, eff := effOf k a b ts.toNat pos, dur := if st < 0 then .forever else .eot }
    else none
  | _ => none

/-- 604.2 FOR P/T ROWS: `[obj, k, a, b, ts, end, src]` with src >= 0 is the effect of a static ability of
object src: it exists only while src is on the battlefield (bf = lsOnBf of the current game); src < 0
and the 6-field form are resolved effects (611.2, no source condition) -/
def decodeG (cl : Nat) (bf : Nat → Bool) : List Int × Nat → Option DEff
  | ([obj, k, a, b, ts, st, src], pos) =>
    if liveRow cl st && (decide (src < 0) || bf src.toNat) then
      some { obj := obj.toNat, eff := effOf k a b ts.toNat pos, dur := if st < 0 then .forever else .eot }
    else none
  | x => decode cl x

/-- BRIDGE: on a row that is not of the 7-field (sourced) form, decodeG is the old decode -/
theorem decodeG_old (cl : Nat) (bf : Nat → Bool) (x : List Int × Nat) (h : x.1.length ≠ 7) : decodeG cl bf x = decode cl x := by
  rcases x with ⟨l, pos⟩
  match l, h with
  | [_, _, _, _, _, _, _], h => simp at h
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

/-- the live store effects -/
def dsOf (g : Game) : List DEff := (g.ext tag).zipIdx.filterMap (decodeG g.cleanups (lsOnBf g))

/-- 613.4b effects of Game.pteffs (EffI.typeC "becomes a p/t creature"), in their list (timestamp) order,
before the store's own 7b rows -/
def dsP (g : Game) : List DEff :=
  g.pteffs.zipIdx.map fun e => { obj := e.1.1, eff := { layer := .ptSet, ts := 0, pos := e.2, f := fun _ => (e.1.2.1, e.1.2.2.1) },
                                 dur := if e.1.2.2.2 then .eot else .forever }

/-- A power and toughness sticker uses its current holder. Rows written by
older builds already have a layer effect for the original holder. -/
def stickerEffect (g : Game) (r : List Int) (pos : Nat) : Option DEff :=
  let current := StickerTrace.holder g.evs r
  if r.getD 2 0 == 2 && decide (0 ≤ current) &&
      (decide (1 ≤ r.getD 8 0) || current != r.getD 3 (-1)) then
    some { obj := current.toNat, eff := effOf 0 (r.getD 5 0) (r.getD 6 0) (r.getD 4 0).toNat pos,
           dur := .forever }
  else none

def dsSticker (g : Game) : List DEff :=
  (g.ext StickerTrace.tag).zipIdx.filterMap (fun (r, pos) => stickerEffect g r pos)

theorem dsSticker_layer (g : Game) (d : DEff) (mem : d ∈ dsSticker g) :
    d.eff.layer = .ptSet := by
  obtain ⟨⟨r, pos⟩, _, found⟩ := List.mem_filterMap.mp mem
  unfold stickerEffect at found
  dsimp only at found
  split at found
  · cases found
    rfl
  · cases found

/-- every resolved P/T effect alive in the game -/
def dsAll (g : Game) : List DEff := (dsP g ++ dsSticker g) ++ dsOf g

theorem erG_setPT (q) (g : Game) : erG (Gm.setPT q g) = erG g := by
  simp only [erG, Gm.setPT, List.map_map]; rfl

/-- layer 1 (the copiable P/T base, 707.2) does not read the P/T layer 7 writes -/
theorem ptB_setPT (base) (q) (g : Game) : ptB base (Gm.setPT q g) = ptB base g := by
  have hl : ∀ o, l1k (Gm.setPT q g) (Gm.upd q g o) = l1k g o := by
    intro o; unfold l1k; rw [erG_setPT]; rfl
  funext i; unfold ptB
  have hf : (Gm.setPT q g).objs.find? (·.p.id == i) = (g.objs.find? (·.p.id == i)).map (Gm.upd q g) := by
    simp only [Gm.setPT, List.find?_map]; rfl
  rw [hf]; cases g.objs.find? (·.p.id == i) with
  | none => rfl
  | some o => simp only [Option.map_some, hl]

/-- THE P/T RULE: layers 7a-7d with dependency (613.8) over static abilities `sab` and the live
effects of the current game, from layer 1: each object's base P/T is the one its copiable values carry
(ptB: printed P/T of the object it is a copy of, or the face-down profile / a copy exception's set value) -/
def ptStore (base : Nat → Int × Int) (sab : Nat → List Sab) : Game → GO → Nat × Int :=
  fun g o => ptD (ptB base g) sab (dsAll g) g o

theorem lsOnBf_setPT (q) (g : Game) : lsOnBf (Gm.setPT q g) = lsOnBf g := by
  funext i; simp only [lsOnBf, Gm.setPT, List.any_map]; rfl

theorem dsAll_setPT (q) (g : Game) : dsAll (Gm.setPT q g) = dsAll g := by
  simp only [dsAll, dsOf, dsSticker, lsOnBf_setPT]; rfl

theorem ptStore_dep (base sab) (q) (g : Game) (o : GO) :
    ptStore base sab (Gm.setPT q g) (Gm.upd q g o) = ptStore base sab g o := by
  unfold ptStore; rw [dsAll_setPT, ptB_setPT]; exact ptD_dep (ptB base g) sab (dsAll g) q g o

/-- THEOREM (611.3a/613.1): recomputing with the store twice = once, for every family of static
abilities and every store: the rule is a legal window P/T rule -/
theorem ptStore_idem (base sab) (g : Game) :
    Gm.setPT (ptStore base sab) (Gm.setPT (ptStore base sab) g) = Gm.setPT (ptStore base sab) g :=
  idem_of_dep _ (ptStore_dep base sab) g

/-- the window state of a game whose P/T rule is the store rule -/
def wgStore (base : Nat → Int × Int) (sab : Nat → List Sab) (g : Game) : WG :=
  { g := g, pt := ptStore base sab, ptIdem := ptStore_idem base sab }

/-! ## the effects that write the store (EffI.gen: no object changes, bookkeeping only) -/

/-- add a row computed on the game as the effect resolves -/
def rowE (row : Game → List Int) : EffI :=
  .gen (fun _ o => o) (fun g => Ext.put g tag (row g)) (fun _ => Ext.kept_id) (Ext.put_book tag row)

@[simp] theorem dsSticker_rowE (row : Game → List Int) (g : Game) :
    dsSticker ((rowE row).run g) = dsSticker g := by
  simp [dsSticker, stickerEffect, rowE, EffI.run, genRun, Ext.put, tag, StickerTrace.tag]

/-- the row of an effect on object t (chosen as it resolves, 611.2c) of kind k, timestamp = the game's
next object number (later than every object present, 613.7a/613.7b), ending at cleanup if eot -/
def mkRow (k : Int) (t : Game → Nat) (a b : Game → Int) (eot : Bool) (g : Game) : List Int :=
  [(t g : Int), k, a g, b g, (g.fresh : Int), if eot then (g.cleanups : Int) else -1]

/-- "t gets +a/+b" (613.4c) -/
def modE (t : Game → Nat) (a b : Game → Int) (eot : Bool) : EffI := rowE (mkRow 1 t a b eot)
/-- "t has base power and toughness a/b" (613.4b) -/
def setE (t : Game → Nat) (a b : Game → Int) (eot : Bool) : EffI := rowE (mkRow 0 t a b eot)
/-- "switch t's power and toughness" (613.4d) -/
def switchE (t : Game → Nat) (eot : Bool) : EffI := rowE (mkRow 2 t (fun _ => 0) (fun _ => 0) eot)

/-- the layered P/T of object o as an Int pair (power may be negative, 208.5/701.10c) -/
def ptI (base : Nat → Int × Int) (sab : Nat → List Sab) (g : Game) (o : GO) : Int × Int :=
  rDep base sab (dsAll g) (erase g) (eraseO o)

/-- 701.10a/b/c: doubling the power (pw) / toughness (tg) of t: "+X" where X is the value as the effect
resolves (for a negative value: "-X" with X the distance from 0, that is, the same signed amount) -/
def doubleE (base : Nat → Int × Int) (sab : Nat → List Sab) (t : Game → Nat) (pw tg eot : Bool) : EffI :=
  modE t (fun g => if pw then ((g.objs.find? (·.p.id == t g)).map (fun o => (ptI base sab g o).1)).getD 0 else 0)
         (fun g => if tg then ((g.objs.find? (·.p.id == t g)).map (fun o => (ptI base sab g o).2)).getD 0 else 0) eot

/-- 701.11a/b/c: tripling: "+X" with X twice the value -/
def tripleE (base : Nat → Int × Int) (sab : Nat → List Sab) (t : Game → Nat) (pw tg eot : Bool) : EffI :=
  modE t (fun g => if pw then 2 * ((g.objs.find? (·.p.id == t g)).map (fun o => (ptI base sab g o).1)).getD 0 else 0)
         (fun g => if tg then 2 * ((g.objs.find? (·.p.id == t g)).map (fun o => (ptI base sab g o).2)).getD 0 else 0) eot

theorem rowE_run (row : Game → List Int) (g : Game) :
    (rowE row).run g = { Ext.put g tag (row g) with objs := g.objs.map (fun o => o) } := rfl

theorem rowE_ext (row : Game → List Int) (g : Game) :
    ((rowE row).run g).ext tag = g.ext tag ++ [row g] ∧ ((rowE row).run g).objs = g.objs ∧
      ((rowE row).run g).cleanups = g.cleanups ∧ ((rowE row).run g).pteffs = g.pteffs := by
  refine ⟨by simp [rowE_run, Ext.put], by simp [rowE_run, Ext.put], rfl, rfl⟩


/-- THEOREM (604.2 for P/T rows): a P/T row of a static ability (7-field form, src ≥ 0) whose source is
not on the battlefield generates no effect: the P/T rule does not see it -/
theorem src_gone (cl : Nat) (bf : Nat → Bool) (obj k a b ts st src : Int) (pos : Nat) (hs : 0 ≤ src)
    (hb : bf src.toNat = false) : decodeG cl bf ([obj, k, a, b, ts, st, src], pos) = none := by
  have : decide (src < 0) = false := by simp; omega
  simp [decodeG, hb, this]

/-- THEOREM (604.2 for P/T rows): while its source is on the battlefield (and its duration runs) the row is
a live effect of its layer on obj -/
theorem src_on (cl : Nat) (bf : Nat → Bool) (obj k a b ts st src : Int) (pos : Nat)
    (hb : bf src.toNat = true) (hl : liveRow cl st = true) :
    decodeG cl bf ([obj, k, a, b, ts, st, src], pos) =
      some { obj := obj.toNat, eff := effOf k a b ts.toNat pos, dur := if st < 0 then .forever else .eot } := by
  simp [decodeG, hb, hl]

end CR.LayerStore

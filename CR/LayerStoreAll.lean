import CR.LayerStore
/-!
# Effects that write the general layer store (Game.lsTag = 69) and what the loop's readers see
Rows `[id, rank, mode, value, timestamp, end]` (Game.lean, THE LAYER STORE): rank 5 colour, 6 keyword
bits, 11 player protection (613.10). The loop reads them in colNow / kw6 / protPl through LayerPass.
* 110.3 / 613.1   a permanent's colour and abilities = printed values modified by every continuous
                  effect in layer and timestamp order (Gm.colNow_eq, Gm.kw6_eq: the loop's readers)
* 611.2c/611.2e   the row names the affected object as the effect resolves and applies at the next read
* 113.10c         of an "add" and a "remove" of the same ability, the later one prevails
* 613.10          a player-affecting row changes what protPl answers
-/
namespace CR.LayerStoreAll
open CR CR.Gm CR.GameValid

/-- add a row to the layer store, computed on the game as the effect resolves (bookkeeping only) -/
def rowE (row : Game → List Int) : EffI :=
  .gen (fun _ o => o) (fun g => Ext.put g lsTag (row g)) (fun _ => Ext.kept_id) (Ext.put_book lsTag row)

/-- the row of an effect of rank r, mode md (0 set, 1 add, 2 remove), value v on id t; timestamp =
the game's next object number (later than every object present), ending at cleanup if eot -/
def mkRow (r : Int) (t : Game → Nat) (md v : Int) (eot : Bool) (g : Game) : List Int :=
  [(t g : Int), r, md, v, (g.fresh : Int), if eot then (g.cleanups : Int) else -1]

def colE (t : Game → Nat) (md v : Int) (eot : Bool) : EffI := rowE (mkRow 5 t md v eot)
def kwE (t : Game → Nat) (md v : Int) (eot : Bool) : EffI := rowE (mkRow 6 t md v eot)
def protE (pl : Game → Nat) (q : Nat) (eot : Bool) : EffI := rowE (mkRow 11 pl 1 q eot)

theorem rowE_run (row : Game → List Int) (g : Game) :
    (rowE row).run g = { Ext.put g lsTag (row g) with objs := g.objs.map (fun o => o) } := rfl

theorem lsRows_rowE (r : Int) (t : Game → Nat) (md v : Int) (g : Game) (i : Nat) (L : Layer)
    (hi : i = t g) (hr : r = (L.rank : Int)) :
    lsRows ((rowE (mkRow r t md v false)).run g) i L = lsRows g i L ++ [⟨L, g.fresh, 0, 0, lsBits md v.toNat⟩] := by
  subst hi hr
  simp [lsRows, rowE_run, Ext.put, mkRow, List.filterMap_append, lsLive]

/-- 611.2c/611.2e + 613.1e on the loop's reader: a colour row written for object t applies to it at the
very next read: with no other colour effect on it, its colour is the row's (set / add / remove) applied
to its printed colour -/
theorem colE_applies (t : Game → Nat) (md v : Int) (g : Game) (s : SB.Perm) (hi : s.id = t g)
    (hc : ∀ e ∈ g.ceffs, e.1 ≠ s.id) (hr : lsRows g s.id .color = []) :
    colNow ((colE t md v false).run g) s = lsBits md v.toNat s.color := by
  rw [colNow_eq]; unfold colE
  rw [lsRows_rowE 5 t md v g s.id .color hi rfl, hr]
  have h0 : colEffs ((rowE (mkRow 5 t md v false)).run g) s = [] := by
    unfold colEffs; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he; have := hc e he; simpa [rowE_run, Ext.put] using this
  rw [h0]; simp [chars, order, List.mergeSort_singleton]

/-- 113.10c on the loop's reader (layer 6): an object with no other layer-6 effect, given an ability
bit by one row and losing it by a later row, does not have it; the reverse order gives it -/
theorem kw_later_wins (t : Game → Nat) (v : Int) (g : Game) (o : GO) (hi : o.p.id = t g)
    (hi2 : o.p.id = t ((kwE t 1 v false).run g))
    (hd : desEff o = []) (hk : kwEffsOf ((kwE t 2 v false).run ((kwE t 1 v false).run g)) o = [])
    (hr : lsRows g o.p.id .ability = []) :
    kw6 ((kwE t 2 v false).run ((kwE t 1 v false).run g)) o =
      lsBits 2 v.toNat (lsBits 1 v.toNat o.p.kw) := by
  rw [kw6_eq, hd, hk]; unfold kwE
  rw [lsRows_rowE 6 _ 2 v _ o.p.id .ability ?_ rfl, lsRows_rowE 6 t 1 v g o.p.id .ability hi rfl, hr]
  · simp [chars, order, List.mergeSort_pair, before, Layer.rank, rowE_run, Ext.put]
  · exact hi2

/-- 613.10 + 702.16 on the loop's reader: a player-protection row on a player with no other
player-stage rows gives that player protection from every source with the quality -/
theorem protE_gives (pl : Game → Nat) (q : Nat) (g : Game) (s : SB.Perm)
    (hr : lsPl g (pl g) = []) (hq : Qual.hits ((protE pl q false).run g) q s = true) :
    protPl ((protE pl q false).run g) (pl g) s = true := by
  have hl : lsPl ((protE pl q false).run g) (pl g) = lsPl g (pl g) ++ [⟨.copy, g.fresh, 0, 0, (· ++ [q])⟩] := by
    simp [lsPl, protE, rowE_run, Ext.put, mkRow, List.filterMap_append, lsLive]
  unfold protPl protQ LayerPass.grp
  rw [hl, hr]
  simp only [List.nil_append, List.mergeSort_singleton, List.length_singleton, sched]
  simp [takeBest, List.any_append, hq]

end CR.LayerStoreAll

import CR.LayerStore
import CR.UNow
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

/-- the old-form row an effect writes, as a map-pass row -/
def rowN (L : Layer) (t : Game → Nat) (md v : Int) (g : Game) : LayerMap.Row Nat :=
  ⟨L, ((t g : Nat) : Int), g.fresh, false, true, fun _ => true, fun _ => true, lsBits md v.toNat, true⟩

theorem lsAll_rowE (r : Int) (rk : Nat) (hrk : r = (rk : Int)) (L : Layer) (t : Game → Nat) (md v : Int) (g : Game) :
    lsAll ((rowE (mkRow r t md v false)).run g) rk L = lsAll g rk L ++ [rowN L t md v g] := by
  subst hrk
  have ho : ((rowE (mkRow rk t md v false)).run g).objs = g.objs := by simp [rowE_run]
  have hN : lsRowN ((rowE (mkRow rk t md v false)).run g) rk L = lsRowN g rk L := by
    funext row; unfold lsRowN lsSel lsOnBf; rw [ho]; rfl
  unfold lsAll; rw [hN]
  simp [rowE_run, Ext.put, mkRow, List.filterMap_append, lsRowN, lsLive, rowN]

/-- two fixed-target non-CDA rows of one layer in store order with non-decreasing timestamps: applied in that order -/
theorem fixed_two {α : Type} (ids : List Nat) (base : LayerMap.M α) (i : Nat) (a b : LayerMap.Row α)
    (hl : a.layer = b.layer) (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts ≤ b.ts)
    (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt) (hr : a.res = b.res) :
    LayerMap.pass ids base i [] [a, b] = b.g (a.g base) := by
  unfold LayerMap.pass; simp only [List.map_nil, List.nil_append, LayerMap.ces_two]
  rw [LayerMap.order_two _ _ (by simp [before, LayerMap.Row.ce, hl, hr]; omega)]
  rw [LayerMap.charPass_one _ _ _ _ a.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [LayerMap.Row.ce, hl])]
  have h1 : [LayerMap.Row.ce 0 a, LayerMap.Row.ce 1 b].filter (LayerMap.cdaR [a, b]) = [] := by
    simp [LayerMap.cdaR, LayerMap.rowOf_0, LayerMap.rowOf_1, ha, hb]
  have h2 : [LayerMap.Row.ce 0 a, LayerMap.Row.ce 1 b].filter (fun e => !LayerMap.cdaR [a, b] e) = [LayerMap.Row.ce 0 a, LayerMap.Row.ce 1 b] := by
    simp [LayerMap.cdaR, LayerMap.rowOf_0, LayerMap.rowOf_1, ha, hb]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  generalize hD : LayerPass.depA (LayerMap.depR ids [a, b]) (LayerMap.cdaR [a, b]) = D
  have hfa : ∀ m m' j, a.hits m j = a.hits m' j := fun m m' j => by simp [LayerMap.Row.hits, hta]
  have hfb : ∀ m m' j, b.hits m j = b.hits m' j := fun m m' j => by simp [LayerMap.Row.hits, htb]
  have d1 : ∀ m o, D m (LayerMap.Row.ce 0 a) o = false := fun m o => by
    subst hD; simp [LayerPass.depA, LayerMap.depR, LayerMap.rowOf_0, hfa m (o.f m)]
  have d2 : ∀ m o, D m (LayerMap.Row.ce 1 b) o = false := fun m o => by
    subst hD; simp [LayerPass.depA, LayerMap.depR, LayerMap.rowOf_1, hfb m (o.f m)]
  have r1 : ∀ m es, ready D m es (LayerMap.Row.ce 0 a) = true := fun m es => by simp [ready, d1]
  have r2 : ∀ m es, ready D m es (LayerMap.Row.ce 1 b) = true := fun m es => by simp [ready, d2]
  have bt : better D base [LayerMap.Row.ce 0 a, LayerMap.Row.ce 1 b] (LayerMap.Row.ce 0 a) (LayerMap.Row.ce 1 b) = true := by
    simp only [better, depRank, r1, r2, ite_true]; simp [LayerMap.Row.ce, hts, hr]
  show (sched D 2 base [LayerMap.Row.ce 0 a, LayerMap.Row.ce 1 b]).1 = _
  simp only [sched, takeBest, bt, ite_true]
  rfl

/-- the store row a fixed-target bit effect of rank 5 / 6 writes, as a row of the one pass -/
def uRowN (L : Layer) (t : Game → Nat) (md v : Int) (g : Game) (get : UNow.CV → Nat) (put : UNow.CV → Nat → UNow.CV) : UNow.URow :=
  ⟨L, ((t g : Nat) : Int), g.fresh, false, true, fun _ => true, fun _ => true, fun c => put c (lsBits md v.toNat (get c))⟩

theorem uRows_colE (t : Game → Nat) (md v : Int) (g : Game) (hg : g.ext lsTag = [])
    (noStickers : g.ext StickerTrace.tag = []) (noLevelGrants : g.ext UNow.levelGrantTag = []) :
    UNow.uRows ((colE t md v false).run g) = [uRowN .color t md v g (fun c : UNow.CV => c.col) fun c v => { c with col := v }] := by
  simp only [lsTag, StickerTrace.tag, UNow.levelGrantTag] at hg noStickers noLevelGrants
  simp [UNow.uRows, rowsT, stationTypeRows, stationForms, parseStationForm, stationFormRank, colE, rowE_run, Ext.put, mkRow, hg, parseT, UNow.uC, UNow.uX, UNow.uN, UNow.uP, UNow.uA, UNow.abilityLines, UNow.levelAbilityLines, UNow.levelGrantTag, noStickers, noLevelGrants, lsTag, StickerTrace.tag,
    lsLive, uRowN, List.filterMap_cons, List.filterMap_nil]

/-- 611.2c/611.2e + 613.1e on the loop's reader (the one pass): a colour row written for object t applies to it
at the very next read: with no other store row and no own effects, its colour is the row's (set / add / remove)
applied to its layer-1 colour -/
theorem colE_applies (t : Game → Nat) (md v : Int) (g : Game) (s : SB.Perm) (hi : s.id = t g)
    (hg : g.ext lsTag = []) (noStickers : g.ext StickerTrace.tag = []) (noLevelGrants : g.ext UNow.levelGrantTag = [])
    (ho : UNow.uOwn ((colE t md v false).run g) (goOf ((colE t md v false).run g) s) = []) :
    colNow ((colE t md v false).run g) s = lsBits md v.toNat (l1 ((colE t md v false).run g) s).color := by
  unfold colNow; rw [UNow.uNow_store _ _ _ ho, uRows_colE t md v g hg noStickers noLevelGrants, UNow.uPass_one]
  simp [UNow.URow.g, UNow.URow.hits, uRowN, hi, UNow.uBase, UNow.cvOf, goOf_p]

theorem uRows_kwE2 (t : Game → Nat) (v : Int) (g : Game) (hg : g.ext lsTag = [])
    (noStickers : g.ext StickerTrace.tag = []) (noLevelGrants : g.ext UNow.levelGrantTag = []) :
    UNow.uRows ((kwE t 2 v false).run ((kwE t 1 v false).run g)) =
      [uRowN .ability t 1 v g (fun c : UNow.CV => c.kw) (fun c v => { c with kw := v }),
       uRowN .ability t 2 v ((kwE t 1 v false).run g) (fun c : UNow.CV => c.kw) (fun c v => { c with kw := v })] := by
  simp only [lsTag, StickerTrace.tag, UNow.levelGrantTag] at hg noStickers noLevelGrants
  simp [UNow.uRows, rowsT, stationTypeRows, stationForms, parseStationForm, stationFormRank, kwE, rowE_run, Ext.put, mkRow, hg, parseT, UNow.uC, UNow.uX, UNow.uN, UNow.uP, UNow.uA, UNow.abilityLines, UNow.levelAbilityLines, UNow.levelGrantTag, noStickers, noLevelGrants, lsTag, StickerTrace.tag,
    lsLive, uRowN, List.filterMap_cons, List.filterMap_nil]

/-- 113.10c on the loop's reader (layer 6 of the one pass): an object with no other store row and no own
effects, given an ability bit by one row and losing it by a later row, does not have it; the reverse order
gives it -/
theorem kw_later_wins (t : Game → Nat) (v : Int) (g : Game) (o : GO) (hi : o.p.id = t g)
    (hi2 : o.p.id = t ((kwE t 1 v false).run g)) (hg : g.ext lsTag = [])
    (clear : g.ext keywordBanTag = [])
    (noStickers : g.ext StickerTrace.tag = []) (noLevelGrants : g.ext UNow.levelGrantTag = [])
    (ho : UNow.uOwn ((kwE t 2 v false).run ((kwE t 1 v false).run g)) o = []) :
    kw6 ((kwE t 2 v false).run ((kwE t 1 v false).run g)) o =
      lsBits 2 v.toNat (lsBits 1 v.toNat (l1 ((kwE t 2 v false).run ((kwE t 1 v false).run g)) o.p).kw) := by
  have clearAfter : keywordBanMask ((kwE t 2 v false).run ((kwE t 1 v false).run g)) o.p.id = 0 := by
    unfold keywordBanMask
    have extUnchanged :
        ((kwE t 2 v false).run ((kwE t 1 v false).run g)).ext keywordBanTag = g.ext keywordBanTag := by
      simp [kwE, rowE_run, Ext.put, keywordBanTag, lsTag]
    rw [extUnchanged, clear]
    rfl
  rw [kw6_eq _ _ clearAfter, UNow.uNow_store _ _ _ ho, uRows_kwE2 t v g hg noStickers noLevelGrants]
  rw [UNow.uPass_fixed_two _ _ (uRowN .ability t 1 v g (fun c : UNow.CV => c.kw) (fun c v => { c with kw := v }))
    (uRowN .ability t 2 v ((kwE t 1 v false).run g) (fun c : UNow.CV => c.kw) (fun c v => { c with kw := v }))
    rfl rfl rfl ?_ rfl ?_ ?_ ?_ ?_]
  simp [UNow.URow.g, UNow.URow.hits, uRowN, ← hi, ← hi2, UNow.uBase, UNow.cvOf]
  · simp [uRowN, kwE, rowE_run, Ext.put]
  · simp [uRowN]
  · simp [uRowN]
  · intro _; rfl
  · intro _; rfl

/-- 613.10 + 702.16 on the loop's reader: a player-protection row on a player with no other
player-stage rows gives that player protection from every source with the quality -/
theorem protE_gives (pl : Game → Nat) (q : Nat) (g : Game) (s : SB.Perm)
    (hr : lsAllPl g = []) (hq : Qual.hits ((protE pl q false).run g) q s = true) :
    protPl ((protE pl q false).run g) (pl g) s = true := by
  have ho : ((protE pl q false).run g).objs = g.objs := by simp [protE, rowE_run]
  have hN : lsRowPl ((protE pl q false).run g) = lsRowPl g := by
    funext row; unfold lsRowPl lsOnBf; rw [ho]; rfl
  have hl : lsAllPl ((protE pl q false).run g) =
      lsAllPl g ++ [⟨.copy, ((pl g : Nat) : Int), g.fresh, false, true, fun _ => true, fun _ => true, (· ++ [q]), true⟩] := by
    unfold lsAllPl; rw [hN]; simp [lsRowPl, protE, rowE_run, Ext.put, mkRow, List.filterMap_append, lsLive]
  unfold protPl protQ
  rw [hl, hr, List.nil_append, LayerMap.pass_one]
  simp [LayerMap.Row.g, LayerMap.Row.hits, hq]

end CR.LayerStoreAll

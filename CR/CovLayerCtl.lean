import CR.Game
/-!
# Layer 2 (control) on the general map pass: store rows (613.1b, 613.7, 604.2)

Game.ctlLive is the LayerMap pass over every object's controller: o's Game.ctleffs records lifted, plus the
store's rank-2 rows (`lsRowC`: `[obj, 2, md, pl, ts, end, cda, src, need]`). These theorems are about the
rows: a row on o decides o's controller; of two rows the newer one is applied last (613.7); a row of a
static ability whose source has left the battlefield does nothing (604.2).
-/
namespace CR.CovLayerCtl
open CR CR.Gm

/-- THEOREM (613.1b on the pass): one live store control row on o, no Game.ctleffs record on o: o's
controller is the row's change applied to o's base controller -/
theorem ctl_store_row (g : Game) (o : GO) (r : LayerMap.Row Nat) (hs : lsAllC g = [r]) (he : ctlEffs g o = [])
    (ht : r.tgt = (o.p.id : Int)) (ha : r.alive = true) : ctlLive g o = r.f (ctlBase g o) := by
  unfold ctlLive; rw [hs, he, LayerMap.pass_one]; simp [LayerMap.Row.g, LayerMap.Row.hits, ht, ha]

/-- THEOREM (613.7 for layer 2 on the pass): of two non-CDA store control rows on o the newer one is
applied last, whatever their order in the store -/
theorem ctl_newer_row (g : Game) (o : GO) (a b : LayerMap.Row Nat) (hs : lsAllC g = [a, b]) (he : ctlEffs g o = [])
    (hl : a.layer = b.layer) (hca : a.cda = false) (hcb : b.cda = false) (hts : a.ts < b.ts)
    (hta : a.tgt = (o.p.id : Int)) (htb : b.tgt = (o.p.id : Int)) (hal : a.alive = true) (hbl : b.alive = true) :
    ctlLive g o = b.f (a.f (ctlBase g o)) := by
  unfold ctlLive
  rw [hs, he, LayerMap.ts_order _ _ _ a b hl hca hcb hts (by rw [hta]; omega) (by rw [htb]; omega)]
  simp [LayerMap.Row.g, LayerMap.Row.hits, hta, htb, hal, hbl]

/-- THEOREM (604.2 for layer 2): a control row of a static ability (cda = 0) whose source src is not on the
battlefield is not alive: it changes no controller -/
theorem ctl_static_off_bf (g : Game) (obj md v ts st src need : Int) (rest : List Int) (r : LayerMap.Row Nat)
    (h : lsRowC g (obj :: 2 :: md :: v :: ts :: st :: 0 :: src :: need :: rest) = some r)
    (hb : lsOnBf g src.toNat = false) : r.alive = false ∧ ∀ m, r.g m = m := by
  simp only [lsRowC] at h
  split at h
  · injection h with h'; subst h'; exact ⟨by simp [hb], fun m => by funext j; simp [LayerMap.Row.g, hb]⟩
  · simp at h

end CR.CovLayerCtl

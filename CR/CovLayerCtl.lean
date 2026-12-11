import CR.UNow
/-!
# Layer 2 (control) on the ONE layer pass: store rows (613.1b, 613.7, 604.2)

Game.ctlLive is the controller projection of UNow.uNow (the one pass over every characteristic). These
theorems are about the store's rows as rows of that pass: a row on o decides o's controller; of two rows the
newer one is applied last (613.7); a row of a static ability whose source is off the battlefield IN THE PASS'S
CURRENT VIEW does nothing (604.2).
-/
namespace CR.CovLayerCtl
open CR CR.Gm CR.UNow

/-- THEOREM (613.1b on the one pass): one live store row on o, no own effects: o's controller is the row's change
applied to o's layer-1 value -/
theorem ctl_store_row (g : Game) (o : GO) (r : URow) (hs : uRows g = [r]) (he : uOwn g o = [])
    (ht : r.tgt = (o.p.id : Int)) (ha : ∀ m, r.alive m = true) :
    ctlLive g o = (r.f (cvOf g.tbase g o)).ctrl := by
  unfold ctlLive; rw [uNow_store _ _ _ he, hs, uPass_one]
  simp [URow.g, URow.hits, ht, ha, uBase_self]

/-- THEOREM (613.7 for layer 2 on the one pass): of two non-CDA store rows on o the newer one is applied last,
whatever their order in the store -/
theorem ctl_newer_row (g : Game) (o : GO) (a b : URow) (hs : uRows g = [a, b]) (he : uOwn g o = [])
    (hl : a.layer = b.layer) (hca : a.cda = false) (hcb : b.cda = false) (hts : a.ts < b.ts)
    (hta : a.tgt = (o.p.id : Int)) (htb : b.tgt = (o.p.id : Int)) (hal : ∀ m, a.alive m = true) (hbl : ∀ m, b.alive m = true) :
    ctlLive g o = (b.f (a.f (cvOf g.tbase g o))).ctrl := by
  unfold ctlLive; rw [uNow_store _ _ _ he, hs]
  rw [uPass_ts_order _ _ a b hl hca hcb hts (by rw [hta]; omega) (by rw [htb]; omega)
    (fun m => by rw [hal, hal]) (fun m => by rw [hbl, hbl])]
  simp [URow.g, URow.hits, hta, htb, hal, hbl, uBase_self]

/-- THEOREM (604.2 for layer 2 on the one pass): a control row of a static ability (cda = 0) whose source src is
not on the battlefield in the pass's current map m is not alive there: it changes nothing -/
theorem ctl_static_off_bf (g : Game) (obj md v ts st src need : Int) (rest : List Int) (r : URow)
    (h : uC g (obj :: 2 :: md :: v :: ts :: st :: 0 :: src :: need :: rest) = some r)
    (m : LayerMap.M CV) (hb : (m src.toNat).bf = false) : r.alive m = false ∧ r.g m = m := by
  simp only [uC] at h
  split at h
  · injection h with h'; subst h'; exact ⟨by simp [srcLive, hb], by funext j; simp [URow.g, srcLive, hb]⟩
  · simp at h

end CR.CovLayerCtl

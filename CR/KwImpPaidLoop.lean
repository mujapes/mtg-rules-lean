import CR.KwEntHook
import CR.KwImpendingLoop
/-!
# 702.176a impending "paid" record on the loop (R56, GAPS 340 (2))

The cast writes the row [spell id] into Game.ext 20 through the card-data hook Rules.castExt
(castMark, leaf data); the loop's resolution step moveStackObj rekeys that row to the new
permanent's id (rkX, like teffs/pteffs). So after resolution LayerType.impE applies to the
permanent: not a creature while it has a time counter, the old layer 4 once the last is removed.
-/
namespace CR.KwImpPaidLoop
open CR CR.SB CR.GameValid CR.GameValidStack CR.Gm CR.KwEntHook

/-- the hub step: rows [t] of ext 20 become [new id] when the spell t resolves to the battlefield -/
theorem rk_mem (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hp : [Int.ofNat t] ∈ g.ext 20) :
    [Int.ofNat g.fresh] ∈ (moveStackObj g t .battlefield).ext 20 := by
  have other (p : SB.Perm) (turn : Nat) (ext : Nat → List (List Int)) :
      battlefieldEntryExt p turn ext 20 = ext 20 := battlefieldEntryExt_other p turn ext 20 (by decide) (by decide) (by decide)
  simp only [moveStackObj, hf, ↓reduceIte]
  rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]
  simp only [other, carrySpellPrevention_other _ _ 20 _ (by decide),
    carryResolvingAbilities_other _ _ 20 _ (by decide), rkX, ite_true, List.mem_map]
  exact ⟨_, hp, by simp⟩

/-- default: no ext 20 rows => the step leaves ext 20 empty -/
theorem rk_default (g : Game) (t : Nat) (h : g.ext 20 = []) : (moveStackObj g t .battlefield).ext 20 = [] := by
  unfold moveStackObj; split
  · exact h
  · dsimp only
    rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]
    simp [battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, entryCounterExt, carrySpellPrevention, carryResolvingAbilities, lsTag, ReplGame.rTag, rkX, h, counterStampTag]

/-- THEOREM (702.176a on the loop): impending paid at cast (row [t]) => the permanent the loop creates is impPaid -/
theorem imp_paid_follows (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hp : [Int.ofNat t] ∈ g.ext 20) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g.fresh ∧
      x.p = entCopyZ g o .battlefield (newP g o) ∧ impPaid (moveStackObj g t .battlefield) x = true := by
  obtain ⟨x, hx, hz, hxp⟩ := resolve_obj g t o hf
  have hid : x.p.id = g.fresh := by rw [hxp]; simp [newP, entO_id]
  refine ⟨x, hx, hz, hid, hxp, ?_⟩
  simp only [impPaid, List.any_eq_true, beq_iff_eq]
  exact ⟨_, rk_mem g t o hf hp, by rw [hid]; rfl⟩

/-- THEOREM: ... and so, with a time counter and no other type effect on it, not a creature (printed types kept) -/
theorem imp_paid_noncreature (base) (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hp : [Int.ofNat t] ∈ g.ext 20) (hR : rowsT (moveStackObj g t .battlefield) = []) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p = entCopyZ g o .battlefield (newP g o) ∧
      ∀ y : GO, y.p.id = x.p.id → 0 < timeN y →
        (∀ e ∈ apTE (moveStackObj g t .battlefield) ++ (moveStackObj g t .battlefield).teffs, e.1 ≠ y.p.id) →
        l1Hit (moveStackObj g t .battlefield) y.p.id = false →
        tyG base (moveStackObj g t .battlefield) y = { start base y with cre := false } := by
  obtain ⟨x, hx, hz, _, hxp, hp2⟩ := imp_paid_follows g t o hf hp
  refine ⟨x, hx, hz, hxp, fun y hy ht hn hl => imp_loop_noncreature base _ y ?_ ht hn hR hl⟩
  simpa [impPaid, hy] using hp2

/-- THEOREM: the last time counter removed => layer 4 is the old one (a creature again if printed so) -/
theorem imp_paid_creature_again (base) (g' : Game) (y : GO) (h0 : timeN y = 0) (hR : rowsT g' = []) (hl : l1Hit g' y.p.id = false) :
    tyG base g' y = tyD base ((apTE g' ++ g'.teffs).map teOf) g' y :=
  imp_loop_creature_again base g' y h0 hR hl

end CR.KwImpPaidLoop

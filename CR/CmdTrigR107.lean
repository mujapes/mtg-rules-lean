import CR.GameTrig
import CR.Emblem
/-!
# R107 harvest of the hub edit GameTrig.cmdAbil: abilities function in the command zone

The loop's trigger collector (`GameTrig.fires`, read by `collect` / the loop's trigC) now takes the
triggered abilities of emblems and of face-up plane, phenomenon, vanguard, scheme and conspiracy
cards in the command zone (113.6p, 114.4); other command-zone objects (a commander card) still have
no functioning triggered abilities there, and a battlefield object behaves as before.
Static abilities are card data read by the layer system (zone-free); activating an ability of a
command-zone object (GameActivate.activate reads battlefield or hand) is still open.
-/
namespace CR.CmdTrigR107
open CR CR.Gm

/-- THEOREM (113.6p, 114.4): a face-up emblem, plane, phenomenon, vanguard, scheme or conspiracy in
the command zone whose triggered ability matches an event triggers it, controlled by its controller -/
theorem cmd_fires (abil : GO → List GPat) (pre post : Game) (e : Event) (o : GO) (k : Nat) (p : GPat)
    (ho : o ∈ (lookIn pre post e).objs) (hz : o.zone = .command) (hc : o.emblem = true ∨ o.p.nontrad = true)
    (hth : trigHas (lookIn pre post e) o k = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true)
    (hk : (abil o)[k]? = some p) (hp : p o e = true) :
    ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ ∈ fires abil pre post e := by
  have hh : hasAbil (lookIn pre post e) o = true := by
    rcases hc with hc | hc <;> simp [hasAbil, cmdAbil, hz, hc]
  unfold fires sourceFires
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, ?_⟩)
  simp only [hh, within, Bool.and_self, if_true]
  have hkl : k < (abil o).length := by
    rcases Nat.lt_or_ge k (abil o).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hkl, by simp [hk, hp, hth]⟩)

/-- THEOREM (114.4 on the emblem the loop's effect makes): an emblem object (Gm.emblemO) has
functioning abilities in the command zone (whether each one is still there: trigHas) -/
theorem emblem_has_abil (g : Game) (pl id : Nat) :
    hasAbil g (emblemO pl id) = true := by
  simp [hasAbil, cmdAbil, emblemO, emblemP]

/-- THEOREM (113.6p by omission, 113.6): an object in the command zone that is neither an emblem nor a
nontraditional card (a commander) has no functioning triggered abilities there -/
theorem cmd_other_silent (g : Game) (o : GO) (hz : o.zone = .command) (he : o.emblem = false)
    (hn : o.p.nontrad = false) : hasAbil g o = false := by
  simp [hasAbil, cmdAbil, onBf, hz, he, hn]

/-- THEOREM (708.2a kept, on the one pass): a face-down object (no rank-13 row, no 305.7 loss) has none of its
triggered abilities, in any zone -/
theorem down_silent (g : Game) (o : GO) (k : Nat) (h : g.down.any (·.1 == o.p.id) = true)
    (ha : (UNow.abilityLines g).filterMap (UNow.uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    trigHas g o k = false := by
  apply trigHas_none
  have hv := abF3_pass g o ha hl
  simp only [abF3, UNow.cvOf, Prod.mk.injEq] at hv
  rw [hv.1]; simp [downNow, h]

end CR.CmdTrigR107

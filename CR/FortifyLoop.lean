import CR.GameAttach
/-!
# 702.67 fortify on the loop (R27)

702.67a "Fortify [cost]" = "[Cost]: Attach this Fortification to target land you control. Activate
only as a sorcery." The activated ability's target check and its resolution are the loop's general
ones; only the target restriction is fortify's own:
* 702.67a target: a land on the battlefield controlled (layer 2) by the Fortification's controller
  (`legalF`; players are never legal: legalF_player; legalF_sound)
* 701.3a/c resolving: the loop's attach (GameAttach.attachG) moves the Fortification onto the land
  with a new timestamp (resolve_attaches); 701.3b protection / already attached: nothing
* 702.67b/301.6 (Fortification attached to a non-land) is a state-based matter, not this file
* sorcery timing is the activated ability's `sorc` flag (602.5d), as for equip (702.6a)
-/
namespace CR.FortifyLoop
open CR CR.Gm

/-! ## on the loop: target legality and the resolving attach (GameAttach.attachG) -/

/-- 702.67a / 608.2b: the loop's target check for fortify activated by Fortification f: a land on
the battlefield controlled (layer 2) by f's controller -/
def legalF (f : Nat) (g : Game) : Tgt → Bool
  | .obj t => match findBf g f, findBf g t with
    | some e, some l => l.p.hasType SB.CT.land && ctlLive g l == ctlLive g e
    | _, _ => false
  | .pl _ => false

theorem legalF_player (f q : Nat) (g : Game) : legalF f g (.pl q) = false := rfl

theorem legalF_sound (f t : Nat) (g : Game) (h : legalF f g (.obj t) = true) :
    ∃ e l, findBf g f = some e ∧ findBf g t = some l ∧ l.p.hasType SB.CT.land = true ∧ ctlLive g l = ctlLive g e := by
  simp only [legalF] at h
  split at h
  · rename_i e l he hl
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨e, l, he, hl, h.1, h.2⟩
  · cases h

/-- THEOREM (702.67a + 701.3a/c on the loop): resolving, a Fortification (not an Aura, not a
creature) attaches to the land: the loop's attach moves it with a new timestamp, unless the land
has protection from it or it is already there (701.3b) -/
theorem resolve_attaches (g : Game) (f t : Nat) (e l : GO) (he : findBf g f = some e) (hl : findBf g t = some l)
    (hne : e.p.id ≠ l.p.id) (ha : e.p.aura = false) (hc : e.p.creatureOrBattle = false)
    (hf : e.p.subs.contains subFortification = true)
    (hp : protFrom g l e.p = false) (hn : e.p.attached ≠ some t)
    (hk : ((!e.p.subs.contains subEquipment || l.p.isCreature) && (!e.p.subs.contains subFortification || l.p.ctype.testBit SB.CT.land)) = true) :
    attachG g f t = attachStamped g f (attachF g t) := by
  have h1 : attachLegal e l = true := by
    have ids : (e.p.id != l.p.id) = true := by simpa using hne
    simp only [attachLegal, ids, ha, hc, hf, Bool.false_eq_true, ite_false, Bool.or_true,
      Bool.true_and, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
    simpa only [hf, Bool.not_true, Bool.false_or] using hk
  have h2 : (e.p.attached != some t) = true := by simpa using hn
  simp [attachG, he, hl, h1, hp, h2]

end CR.FortifyLoop

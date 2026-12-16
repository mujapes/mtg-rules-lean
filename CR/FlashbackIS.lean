import CR.KwGraveCast
/-!
# 702.34a "...if the resulting spell is an instant or sorcery spell" (R37, GAPS 344 residual) — a LEAF

Flashback reads "You may cast this card from your graveyard if the resulting spell is an instant or sorcery
spell by paying [cost] rather than paying its mana cost." CR/KwGraveCast.gycOf gives every flashback card the
graveyard permission. `gycIS isIS kw` gives it only when the spell would be an instant or sorcery (card
data isIS nm: the card's spell types; OWN CALL HOLES R37-2: the types the spell will have are the card's
printed ones, as no effect on the loop changes a card's type in a graveyard before casting); the other
keywords are unchanged.
* fb_needs_is: a flashback card that would not be an instant or sorcery spell has no permission, so the
  loop's castC never uses one for it (no_gy_use)
* fb_is_same / others_same: otherwise the card data is gycOf's (alt_forced etc. apply unchanged)
-/
namespace CR.FlashbackIS
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GraveCastLoop CR.KwGraveCast

def gate (isIS : Nat → Bool) (nm : Nat) : GyKw → Option (Option Nat × Bool)
  | .flashback j => if isIS nm then some (perm (.flashback j)) else none
  | k => some (perm k)

/-- the card data for Rules.gyc with flashback's type condition -/
def gycIS (isIS : Nat → Bool) (kw : Nat → Option GyKw) : Nat → Option (Option Nat × Bool) :=
  fun nm => (kw nm).bind (gate isIS nm)

/-- THEOREM (702.34a): a flashback card whose spell would not be an instant or sorcery has no graveyard permission -/
theorem fb_needs_is (isIS kw) (nm j : Nat) (hk : kw nm = some (.flashback j)) (hi : isIS nm = false) :
    gycIS isIS kw nm = none := by
  simp [gycIS, hk, gate, hi]

/-- THEOREM: an instant or sorcery flashback card keeps the permission of KwGraveCast -/
theorem fb_is_same (isIS kw) (nm j : Nat) (hk : kw nm = some (.flashback j)) (hi : isIS nm = true) :
    gycIS isIS kw nm = gycOf kw nm := by
  simp [gycIS, gycOf, hk, gate, hi]

/-- THEOREM: the other graveyard keywords are unchanged -/
theorem others_same (isIS kw) (nm : Nat) (hk : ∀ j, kw nm ≠ some (.flashback j)) :
    gycIS isIS kw nm = gycOf kw nm := by
  unfold gycIS gycOf
  cases h : kw nm with
  | none => rfl
  | some k => cases k with
    | flashback j => exact absurd h (hk j)
    | _ => rfl

/-- THEOREM (702.34a, 601.3 on the loop): such a card in its owner's graveyard is never cast through its own permission -/
theorem no_gy_use (R : Rules) (isIS kw) (hR : R.gyc = gycIS isIS kw) (g : Game) (pl i : Nat) (o : GO) (j : Nat)
    (ho : g.objs.find? (fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl) = some o)
    (noExtra : extraGraveCasts g pl i = []) (noMayhem : mayhemCastOffer R g i o.p.name = none) (hk : kw o.p.name = some (.flashback j)) (hi : isIS o.p.name = false) : gyUse R g pl i = false :=
  no_perm R g pl i o ho (by
    have h := fb_needs_is isIS kw _ j hk hi
    simp [gyPermission, mayhemPermission, hR, h, noMayhem, noExtra])

end CR.FlashbackIS

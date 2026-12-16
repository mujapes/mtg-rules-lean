import CR.GraveCastLoop
/-!
# Graveyard-casting keywords as card data for the loop (R35, GAPS 344)

* 702.34a flashback: cast from the graveyard for the flashback cost (an alternative cost); exiled
  instead whenever it would leave the stack.
* 702.138a escape: cast from the graveyard for the escape cost (an alternative cost); not exiled.
* 702.180a harmonize: cast from the graveyard for the harmonize cost; exiled instead.
* 702.133a jump-start: cast from the graveyard for its mana cost plus discarding a card; exiled instead.
* 702.81a retrace: cast from the graveyard for its mana cost plus discarding a land card; not exiled.

`gycOf kw` turns each card's graveyard keyword into `Rules.gyc`. The theorems below are about the
loop's castC with that card data (GraveCastLoop): which cost it is cast for and whether the spell
it becomes carries the exile row read by `leaveStack`.
Not modelled here: the discard additional costs of jump-start/retrace (a discard cast cost part, GAPS
344), escape's "exile N other cards" (Rules.xexi exists, card data), flashback granted by an effect
(Rules.gyc is printed card data; a granted permission would be an EffI writing a permission row).
-/
namespace CR.KwGraveCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GraveCastLoop

inductive GyKw where
  | flashback (j : Nat)
  | escape (j : Nat)
  | harmonize (j : Nat)
  | jumpstart
  | retrace

/-- the permission each keyword gives: (alternative cost index, exiled instead?) -/
def perm : GyKw → Option Nat × Bool
  | .flashback j => (some j, true)
  | .escape j => (some j, false)
  | .harmonize j => (some j, true)
  | .jumpstart => (none, true)
  | .retrace => (none, false)

/-- the card data for Rules.gyc -/
def gycOf (kw : Nat → Option GyKw) : Nat → Option (Option Nat × Bool) := fun nm => (kw nm).map perm

/-- the keywords whose spells are exiled instead of leaving the stack anywhere else -/
theorem exiles (k : GyKw) : (perm k).2 = true ↔ (∃ j, k = .flashback j) ∨ (∃ j, k = .harmonize j) ∨ k = .jumpstart := by
  cases k <;> simp [perm]

/-- 702.34a/702.138a/702.180a: cast from the graveyard, a flashback, escape or harmonize card is cast
for exactly that alternative cost -/
theorem alt_forced (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm : Nat)
    (k : GyKw) (hk : kw nm = some k) (hu : gyUse R g pl i = true) (alt : Option Nat)
    (noMayhem : mayhemPermission R g pl i nm = none) :
    gyChoiceOK R g pl i nm alt = true ↔ alt = (perm k).1 :=
  gy_alt R g pl i nm alt (perm k) hu (by rw [hR]; simp [gycOf, hk]) noMayhem

/-- 702.133a/702.81a: jump-start and retrace are cast from the graveyard for the mana cost (no alternative cost) -/
theorem mana_cost_from_gy (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm : Nat)
    (hk : kw nm = some .jumpstart ∨ kw nm = some .retrace) (hu : gyUse R g pl i = true) (alt : Option Nat)
    (noMayhem : mayhemPermission R g pl i nm = none) :
    gyChoiceOK R g pl i nm alt = true ↔ alt = none := by
  rcases hk with hk | hk
  · exact alt_forced R kw hR g pl i nm _ hk hu alt noMayhem
  · exact alt_forced R kw hR g pl i nm _ hk hu alt noMayhem

/-- 702.34a: a flashback card cast from the graveyard: the spell it becomes (id g.fresh) carries the
exile row as the cast goes through, so it is exiled whenever it leaves the stack (exiled_instead) -/
theorem flashback_marked (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm j : Nat)
    (hk : kw nm = some (.flashback j)) (hu : gyUse R g pl i = true) (fd : Bool) (sp : Nat) (ad : List Nat)
    (h11 : ∀ r ∈ R.castExt nm (some j) g.fresh, r.1 ≠ 11) :
    (castMark R fd (some j) nm g sp ad (gxOf R g pl i nm (some j))).ext 11 = g.ext 11 ++ [[Int.ofNat g.fresh]] := by
  rw [gx_some R g pl i nm (some j) true hu (by rw [hR]; simp [gycOf, hk, perm]), castMark_ext, cxMark_other _ _ _ h11]
  exact mark_exile_row pl i g

/-- Jump-start uses the mana cost but still records the exile replacement for
the new spell when its graveyard permission is used. -/
theorem jumpStart_marked (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw)
    (g : Game) (pl i nm : Nat) (hk : kw nm = some .jumpstart)
    (hu : gyUse R g pl i = true) (fd : Bool) (sp : Nat) (ad : List Nat)
    (h11 : ∀ r ∈ R.castExt nm none g.fresh, r.1 ≠ 11) :
    (castMark R fd none nm g sp ad (gxOf R g pl i nm none)).ext 11 =
      g.ext 11 ++ [[Int.ofNat g.fresh]] := by
  rw [gx_some R g pl i nm none true hu (by rw [hR]; simp [gycOf, hk, perm]),
    castMark_ext, cxMark_other _ _ _ h11]
  exact mark_exile_row pl i g

/-- 702.138a/702.81a: an escape or retrace card cast from the graveyard carries no exile row: it goes
where it would go (an escaped permanent spell resolves onto the battlefield, a retraced spell to the graveyard) -/
theorem not_exiled (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm : Nat) (k : GyKw)
    (hk : kw nm = some k) (hx : (perm k).2 = false) (hu : gyUse R g pl i = true) (fd : Bool) (sp : Nat) (ad : List Nat)
    (h11 : ∀ r ∈ R.castExt nm (perm k).1 g.fresh, r.1 ≠ 11) :
    (castMark R fd (perm k).1 nm g sp ad (gxOf R g pl i nm (perm k).1)).ext 11 = g.ext 11 := by
  rw [gx_some R g pl i nm (perm k).1 false hu (by rw [hR]; simp [gycOf, hk]; rw [← hx]), castMark_ext, cxMark_other _ _ _ h11]
  exact mark_no_exile pl i g

end CR.KwGraveCast

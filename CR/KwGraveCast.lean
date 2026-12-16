import CR.GraveCastLoop
/-!
# Graveyard-casting keywords as card data for the loop (R35, GAPS 344)

* 702.34a flashback: cast from the graveyard for the flashback cost (an alternative cost); exiled
  instead whenever it would leave the stack.
* 702.138a escape: cast from the graveyard for the escape cost (an alternative cost); not exiled.
* 702.180a harmonize: cast from the graveyard for the harmonize cost; exiled instead.
* 702.133a jump-start: cast an instant or sorcery from the graveyard by discarding a card as an additional cost; exiled instead.
* 702.81a retrace: cast from the graveyard by discarding a land card as an additional cost; not exiled.

`gycOf kw` turns each card's graveyard keyword into `Rules.gyc`. The theorems below are about the
loop's castC with that card data (GraveCastLoop): which cost it is cast for and whether the spell
it becomes carries the exile row read by `leaveStack`.
The cast loop reads the discard choice from extension tag 210 and pays it
before collecting the cast and discard triggers. Escape's exile cost uses
card data via Rules.xexi. Flashback granted by an effect remains open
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

/-- Flashback, escape and harmonize prescribe their alternative cost. -/
theorem alt_forced (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm : Nat)
    (k : GyKw) (hk : kw nm = some k) (hu : gyUse R g pl i = true) (alt : Option Nat)
    (fixed : (perm k).1.isSome = true) (noMayhem : mayhemPermission R g pl i nm = none)
    (noExtra : extraGraveCastAt g pl i alt = none)
    (automatic : graveCastChoice g pl i = none) :
    gyChoiceOK R g pl i nm alt = true ↔ alt = (perm k).1 := by
  cases k <;> simp only [perm, Option.isSome_none, Bool.false_eq_true] at fixed ⊢
  · exact gy_alt R g pl i nm alt _ true hu (by rw [hR]; simp [gycOf, hk, perm]) noMayhem noExtra automatic
  · exact gy_alt R g pl i nm alt _ false hu (by rw [hR]; simp [gycOf, hk, perm]) noMayhem noExtra automatic
  · exact gy_alt R g pl i nm alt _ true hu (by rw [hR]; simp [gycOf, hk, perm]) noMayhem noExtra automatic

/-- The cost is chosen independently of the retrace or jump-start
permission, which supplies the additional discard. -/
theorem cost_from_gy (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm : Nat)
    (hk : kw nm = some .jumpstart ∨ kw nm = some .retrace) (hu : gyUse R g pl i = true) (alt : Option Nat)
    (notReserved : mayhemChoiceOK R nm alt = true)
    (ordinary : extraGraveCastReserved g pl i alt = false)
    (automatic : graveCastChoice g pl i = none) :
    gyChoiceOK R g pl i nm alt = true := by
  rcases hk with hk | hk
  · exact gy_no_prescribed_cost R g pl i nm alt true hu (by rw [hR]; simp [gycOf, hk, perm]) notReserved ordinary automatic
  · exact gy_no_prescribed_cost R g pl i nm alt false hu (by rw [hR]; simp [gycOf, hk, perm]) notReserved ordinary automatic

/-- 702.34a: a flashback card cast from the graveyard: the spell it becomes (id g.fresh) carries the
exile row as the cast goes through, so it is exiled whenever it leaves the stack (exiled_instead) -/
theorem flashback_marked (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm j : Nat)
    (hk : kw nm = some (.flashback j)) (hu : gyUse R g pl i = true) (fd : Bool) (sp : Nat) (ad : List Nat)
    (automatic : graveCastChoice g pl i = none)
    (h11 : ∀ r ∈ R.castExt nm (some j) g.fresh, r.1 ≠ 11) :
    (castMark R fd (some j) nm g sp ad (gxOf R g pl i nm (some j))).ext 11 = g.ext 11 ++ [[Int.ofNat g.fresh]] := by
  rw [gx_some R g pl i nm (some j) true hu (by rw [hR]; simp [gycOf, hk, perm]) automatic, castMark_ext, cxMark_other _ _ _ h11]
  exact mark_exile_row pl i g

/-- Jump-start uses the mana cost but still records the exile replacement for
the new spell when its graveyard permission is used. -/
theorem jumpStart_marked (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw)
    (g : Game) (pl i nm : Nat) (hk : kw nm = some .jumpstart)
    (hu : gyUse R g pl i = true) (fd : Bool) (sp : Nat) (ad : List Nat)
    (automatic : graveCastChoice g pl i = none)
    (h11 : ∀ r ∈ R.castExt nm none g.fresh, r.1 ≠ 11) :
    (castMark R fd none nm g sp ad (gxOf R g pl i nm none)).ext 11 =
      g.ext 11 ++ [[Int.ofNat g.fresh]] := by
  rw [gx_some R g pl i nm none true hu (by rw [hR]; simp [gycOf, hk, perm]) automatic,
    castMark_ext, cxMark_other _ _ _ h11]
  exact mark_exile_row pl i g

/-- 702.138a/702.81a: an escape or retrace card cast from the graveyard carries no exile row: it goes
where it would go (an escaped permanent spell resolves onto the battlefield, a retraced spell to the graveyard) -/
theorem not_exiled (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw) (g : Game) (pl i nm : Nat) (k : GyKw)
    (hk : kw nm = some k) (hx : (perm k).2 = false) (hu : gyUse R g pl i = true) (fd : Bool) (sp : Nat) (ad : List Nat)
    (automatic : graveCastChoice g pl i = none)
    (h11 : ∀ r ∈ R.castExt nm (perm k).1 g.fresh, r.1 ≠ 11) :
    (castMark R fd (perm k).1 nm g sp ad (gxOf R g pl i nm (perm k).1)).ext 11 = g.ext 11 := by
  rw [gx_some R g pl i nm (perm k).1 false hu (by rw [hR]; simp [gycOf, hk]; rw [← hx]) automatic, castMark_ext, cxMark_other _ _ _ h11]
  exact mark_no_exile pl i g

/-- The cast request selects the discard constraint from its static
graveyard permission. Ordinary cast permissions do not charge that cost. -/
theorem discard_required (R : Rules) (kw : Nat → Option GyKw) (hR : R.gyc = gycOf kw)
    (g : Game) (pl card nm : Nat) (used : gyUse R g pl card = true)
    (automatic : graveCastChoice g pl card = none) :
    graveDiscardRequired R g pl card nm none =
      match kw nm with
      | some .retrace => some true
      | some .jumpstart => some false
      | _ => none := by
  cases keyword : kw nm with
  | none => simp [graveDiscardRequired, used, automatic, hR, gycOf, keyword]
  | some k => cases k <;> simp [graveDiscardRequired, used, gyPermissionAtCost, automatic, hR, gycOf, keyword, perm, Option.filter]

/-- When there is no competing mayhem permission, changing the cost
does not change the discard requirement or the exile designation. -/
theorem discard_permission_at_cost (R : Rules) (g : Game) (pl card name : Nat)
    (alt : Option Nat) (exile : Bool) (used : gyUse R g pl card = true)
    (permission : R.gyc name = some (none, exile))
    (noMayhem : mayhemPermission R g pl card name = none)
    (noExtra : extraGraveCastAt g pl card alt = none)
    (notReserved : mayhemChoiceOK R name alt = true)
    (ordinary : extraGraveCastReserved g pl card alt = false)
    (automatic : graveCastChoice g pl card = none) :
    graveDiscardRequired R g pl card name alt = some (!exile) ∧
      gxOf R g pl card name alt = some (pl, card, exile) := by
  cases alt <;>
    simp [graveDiscardRequired, gxOf, used, gyPermissionAtCost, automatic, permission, noMayhem, noExtra, notReserved, ordinary, Option.filter]

/-- A cast using either discard permission commits only when it has a
chosen card, the cast pushes its spell, and that discard resolves. -/
theorem discard_cast_success (R ctr cpy dest tgt legal X ap pl card land choice cc) :
    (fcCastAct R ctr cpy dest tgt legal X ap pl card (some (.discard land)) choice cc).isSome = true ↔
      ∃ id, choice = some id ∧
        let cast := capply R ctr cpy dest tgt legal X (.t (.base (.cast pl card))) cc
        cast.c.ps.s.stack = (cc.c.ps.s.g.fresh, 0) :: cc.c.ps.s.stack ∧
          (land || jumpStartSpellOK cast.c.ps.s.g cc.c.ps.s.g.fresh) = true ∧
          (graveDiscardPayment R cast.c.ps.s.g pl id land).isSome = true := by
  cases choice with
  | none => simp [fcCastAct]
  | some id =>
    let cast := capply R ctr cpy dest tgt legal X (.t (.base (.cast pl card))) cc
    by_cases pushed : cast.c.ps.s.stack = (cc.c.ps.s.g.fresh, 0) :: cc.c.ps.s.stack
    · cases typed : (land || jumpStartSpellOK cast.c.ps.s.g cc.c.ps.s.g.fresh) <;>
        cases paid : graveDiscardPayment R cast.c.ps.s.g pl id land <;>
        simp [fcCastAct, ← show cast = capply R ctr cpy dest tgt legal X (.t (.base (.cast pl card))) cc from rfl,
          graveCastSpellOK, graveCastPayment, pushed, typed, paid]
    · simp [fcCastAct, ← show cast = capply R ctr cpy dest tgt legal X (.t (.base (.cast pl card))) cc from rfl,
        pushed]

/-- The selected additional permission supplies its own exile
designation and does not use a discard attached to the printed permission. -/
theorem extra_fixed_cast (R : Rules) (g : Game) (pl card nm alt : Nat) (exile : Bool)
    (used : gyUse R g pl card = true)
    (printed : (R.gyc nm).filter (fun p => p.1 == some alt) = none)
    (mayhem : (mayhemPermission R g pl card nm).filter (fun p => p.1 == some alt) = none)
    (extra : extraGraveCastAt g pl card (some alt) = some (some alt, exile))
    (automatic : graveCastChoice g pl card = none) :
    gyChoiceOK R g pl card nm (some alt) = true ∧
      gxOf R g pl card nm (some alt) = some (pl, card, exile) ∧
      graveDiscardRequired R g pl card nm (some alt) = none := by
  have selected : gyPermissionAtCost R g pl card nm (some alt) = some (some alt, exile) := by
    simp [gyPermissionAtCost, automatic, printed, mayhem, extra]
  exact ⟨by simp [gyChoiceOK, used, selected],
    by simp [gxOf, used, selected],
    by
      cases data : R.gyc nm with
      | none => simp [graveDiscardRequired, used, selected, data, automatic]
      | some p =>
        obtain ⟨cost, flag⟩ := p
        cases cost <;> simp [graveDiscardRequired, used, selected, data, automatic]⟩

/-- An additional graveyard-only cost cannot pay for a cast from hand. -/
theorem extra_cost_only_from_graveyard (R : Rules) (g : Game) (pl card nm alt : Nat)
    (unused : gyUse R g pl card = false)
    (extra : extraGraveCastReserved g pl card (some alt) = true) :
    gyChoiceOK R g pl card nm (some alt) = false := by
  simp [gyChoiceOK, unused, extra]

#guard
  let cost : Cost := ⟨{}, 1, 0, {}⟩
  let rules (keyword : GyKw) : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => cost, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true,
      gyc := gycOf (fun name => if name == 5 then some keyword else none),
      alts := fun name => if name == 5 then [⟨{}, 0, 0, {}⟩] else [] }
  let spell : SB.Perm :=
    { id := 1, ctrl := 0, name := 5, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.sorcery }
  let payment : SB.Perm := { spell with id := 2, name := 6 }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let run (keyword : GyKw) (land : Bool) (choice : List (List Int)) (alt : Option Nat) (permanent : Bool) (mayhem extra : Bool) (permission : Option GraveCastSource) (receipt : Bool) (duration : Option Bool) :=
    let g : Game :=
      { objs := [{ zone := .graveyard, p := if permanent then { spell with ctype := 1 <<< SB.CT.artifact } else spell },
                 { zone := .hand, p := { payment with ctype := if land then 1 <<< SB.CT.land else 0 } }],
        pls := [player, player], fresh := 3,
        ext := fun tag => if tag == graveDiscardChoiceTag then choice
          else if tag == discardReceiptTag && receipt then [[0, 1]] else [] }
    let g := if extra then (grantExtraGraveCastEffect 0 1 0 true).run g else g
    let g := match permission with
      | none => g
      | some (.extra index) =>
        chooseGraveCast ((grantExtraGraveCastEffect 0 1 0 false).run g) 0 1 (.extra index)
      | some source => chooseGraveCast g 0 1 source
    let g := match duration with
      | none => g
      | some expired =>
        let granted := (grantExtraGraveCastEffect 0 1 0 true true).run g
        if expired then cleanupG granted else granted
    let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := g }, active := 0, holder := 0, passes := 0 }, pools := [{ c := 1 }, {}] } } }
    let r := if mayhem then { rules keyword with mayhem := fun name => if name == 5 then some (if receipt then none else some 0) else none }
      else rules keyword
    (fcstep r (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false start (.castC 1 0 0 [] alt)).cc.c
  let retraced := run .retrace true [[0, 1, 2]] none false false false none false none
  let jumped := run .jumpstart false [[0, 1, 2]] none false false false none false none
  let wrong := run .retrace false [[0, 1, 2]] none false false false none false none
  let missing := run .jumpstart false [] none false false false none false none
  let alternateRetrace := run .retrace true [[0, 1, 2]] (some 0) false false false none false none
  let alternateJump := run .jumpstart false [[0, 1, 2]] (some 0) false false false none false none
  let permanent := run .jumpstart false [[0, 1, 2]] none true false false none false none
  let reserved := run .retrace true [[0, 1, 2]] (some 0) false true false none false none
  let printedAndExtra := run .retrace true [[0, 1, 2]] none false false true none false none
  let choseExtra := run .retrace true [] (some 0) false false true none false none
  let secondExtra := run .retrace true [] (some 0) false false true (some (.extra 1)) false none
  let invalidExtra := run .retrace true [[0, 1, 2]] (some 0) false false true (some (.extra 2)) false none
  let wrongCost := run .retrace true [[0, 1, 2]] none false false true (some (.extra 1)) false none
  let useMayhem := run .jumpstart false [] none false true false (some .mayhem) true none
  let usePrinted := run .jumpstart false [[0, 1, 2]] none false true false (some .printed) true none
  let missingReceipt := run .jumpstart false [[0, 1, 2]] none false true false (some .mayhem) false none
  let temporary := run .retrace true [] (some 0) false false false none false (some false)
  let expired := run .retrace true [[0, 1, 2]] (some 0) false false false none false (some true)
  temporary.ps.s.stack == [(3, 0)] && temporary.ps.s.g.ext 11 == [[3]] &&
    expired.ps.s.stack.isEmpty && expired.ps.s.g.fresh == 3 &&
  useMayhem.ps.s.stack == [(3, 0)] && (useMayhem.ps.s.g.ext 11).isEmpty &&
    (findHand useMayhem.ps.s.g 0 2).isSome &&
    usePrinted.ps.s.stack == [(3, 0)] && usePrinted.ps.s.g.ext 11 == [[3]] &&
    (objById usePrinted.ps.s.g 4).any (·.zone == .graveyard) &&
    missingReceipt.ps.s.stack.isEmpty &&
  secondExtra.ps.s.stack == [(3, 0)] && (secondExtra.ps.s.g.ext 11).isEmpty &&
    (findHand secondExtra.ps.s.g 0 2).isSome &&
    invalidExtra.ps.s.stack.isEmpty && invalidExtra.ps.s.g.fresh == 3 &&
    wrongCost.ps.s.stack.isEmpty && wrongCost.ps.s.g.fresh == 3 &&
  printedAndExtra.ps.s.stack == [(3, 0)] && (printedAndExtra.ps.s.g.ext 11).isEmpty &&
    (objById printedAndExtra.ps.s.g 4).any (·.zone == .graveyard) &&
    choseExtra.ps.s.stack == [(3, 0)] && choseExtra.ps.s.g.ext 11 == [[3]] &&
    (findHand choseExtra.ps.s.g 0 2).isSome &&
    retraced.ps.s.stack == [(3, 0)] && (objById retraced.ps.s.g 4).any (·.zone == .graveyard) &&
    (retraced.ps.s.g.ext 11).isEmpty &&
    jumped.ps.s.stack == [(3, 0)] && (objById jumped.ps.s.g 4).any (·.zone == .graveyard) &&
    jumped.ps.s.g.ext 11 == [[3]] &&
    wrong.ps.s.stack.isEmpty && wrong.ps.s.g.fresh == 3 && (findHand wrong.ps.s.g 0 2).isSome &&
    (wrong.pools.head?).any (·.c == 1) && (jumped.pools.head?).any (·.c == 0) &&
    missing.ps.s.stack.isEmpty && missing.ps.s.g.fresh == 3 && (findHand missing.ps.s.g 0 2).isSome &&
    alternateRetrace.ps.s.stack == [(3, 0)] && (alternateRetrace.pools.head?).any (·.c == 1) &&
    (objById alternateRetrace.ps.s.g 4).any (·.zone == .graveyard) &&
    alternateJump.ps.s.stack == [(3, 0)] && (alternateJump.pools.head?).any (·.c == 1) &&
    (objById alternateJump.ps.s.g 4).any (·.zone == .graveyard) && alternateJump.ps.s.g.ext 11 == [[3]] &&
    permanent.ps.s.stack.isEmpty && permanent.ps.s.g.fresh == 3 && (findHand permanent.ps.s.g 0 2).isSome &&
    reserved.ps.s.stack.isEmpty && reserved.ps.s.g.fresh == 3

/-- A modal card can use its front face's costless Mayhem permission
while proposing the other spell face. -/
theorem modal_mayhem_permission (R : Rules) (g : Game) (owner card : Nat) (o : GO)
    (found : objById g card = some o) (modal : o.lay = Lay.mdfc)
    (front : R.mayhem (graveAbilityName o) = some none)
    (nonland : R.isLand o.p.name = false)
    (discarded : wasDiscardedThisTurn g owner card = true) :
    mayhemPermission R g owner card o.p.name = some (none, false) := by
  simp [mayhemPermission, mayhemCastOffer, found, modal, front, nonland, discarded]

/-- A modal spell's Mayhem slot carries the price and hybrid symbols
from its front face, after the selected face's existing cost choices. -/
theorem modal_mayhem_price (R : Rules) (g : Game) (pl : Nat) (o : GO) (frontSlot : Nat) (price : Cost)
    (offer : modalMayhemPrice R o = some (frontSlot, price)) :
    let slot := (R.alts o.p.name ++ ckCosts o .alt).length
    (ckR R o).mayhem o.p.name = some (some slot) ∧
      ((ckR R o).alts o.p.name)[slot]? = some price ∧
      (ckR R o).hybridSymbols o.p.name (some slot) =
        R.hybridSymbols (graveAbilityName o) (some frontSlot) ∧
      (ckR R o).altOK g pl o.p.name slot =
        R.altOK g pl (graveAbilityName o) frontSlot := by
  simp [ckR, offer]

end CR.KwGraveCast

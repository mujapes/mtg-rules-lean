import CR.KwGraveCast
import CR.FaceStep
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

/-- Snapshot the owner's instant and sorcery cards in the graveyard.
The supplied index is the configured flashback price for that card. -/
def flashbackGrantRows (g : Game) (owner : Nat) (costIndex : Nat → Option Nat) : List (List Int) :=
  g.objs.filterMap fun card =>
    let front := nrmP card card.p
    if card.zone == .graveyard && card.owner == owner && front.nonperm then
      (costIndex front.name).map fun cost =>
        [Int.ofNat owner, Int.ofNat card.p.id, Int.ofNat cost, 1, Int.ofNat g.cleanups, 1]
    else none

/-- Grant flashback until end of turn to the selected cards owned by
the player. The grant follows each current object and expires at cleanup. -/
def grantGraveyardFlashback (owner : Nat) (costIndex : Nat → Option Nat) : EffI :=
  .book (fun g => { g with ext := fun tag =>
    if tag == extraGraveCastTag then g.ext tag ++ flashbackGrantRows g owner costIndex else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def sameCost (a b : Cost) : Bool :=
  decide (a.colored = b.colored ∧ a.generic = b.generic ∧ a.snowS = b.snowS ∧ a.phy = b.phy)

private def sameHybridCost : List (Cost × Cost) → List (Cost × Cost) → Bool
  | [], [] => true
  | a :: as, b :: bs => sameCost a.1 b.1 && sameCost a.2 b.2 && sameHybridCost as bs
  | _, _ => false

private def flashbackManaCostIndex (R : Rules) (costIndex : Nat → Option Nat)
    (name : Nat) : Option Nat := do
  let index ← costIndex name
  let offered ← (R.alts name)[index]?
  if !R.noMC name && sameCost offered (R.cost name) &&
      sameHybridCost (R.hybridSymbols name (some index)) (R.hybridSymbols name none)
  then some index else none

/-- Snapshot one price per castable split half. Each row can only be used
when the proposed spell has that half's name. -/
def flashbackManaCostRows (g : Game) (R : Rules) (owner : Nat)
    (costIndex : Nat → Option Nat) : List (List Int) :=
  g.objs.flatMap fun card =>
    if card.zone == .graveyard && card.owner == owner then
      let split := card.lay == Lay.split || card.lay == Lay.fuse
      let faces := if split then card.alt.take 2 else [nrmP card card.p]
      faces.filterMap fun face =>
        if face.nonperm then
          (flashbackManaCostIndex R costIndex face.name).map fun cost =>
            [Int.ofNat owner, Int.ofNat card.p.id, Int.ofNat cost, 1, Int.ofNat g.cleanups, 1,
              Int.ofNat face.name]
        else none
    else []

/-- Past in Flames-style effects use the resulting spell's mana cost
as its flashback price. Each configured slot must carry that mana cost. -/
def grantFlashbackAtManaCost (R : Rules) (owner : Nat) (costIndex : Nat → Option Nat) : EffI :=
  .book (fun g => { g with ext := fun tag =>
    if tag == extraGraveCastTag then g.ext tag ++ flashbackManaCostRows g R owner costIndex else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem flashback_mana_cost_grant_records (g : Game) (R : Rules) (owner : Nat)
    (costIndex : Nat → Option Nat) :
    ((grantFlashbackAtManaCost R owner costIndex).run g).ext extraGraveCastTag =
      g.ext extraGraveCastTag ++ flashbackManaCostRows g R owner costIndex := by
  simp [grantFlashbackAtManaCost, EffI.run]

theorem flashback_grant_rejects_other_face (g : Game) (owner card index name : Nat)
    (grant : ExtraGraveCast) (o : GO)
    (entry : (activeExtraGraveCasts g owner card)[index]? = some grant)
    (flashback : grant.flashback = true) (face : grant.faceName = some name)
    (found : objById g card = some o) (different : name ≠ o.p.name) :
    extraGraveCastByIndex g owner card index = none := by
  simp [extraGraveCastByIndex, entry, ExtraGraveCast.castable, flashback, face, found, different]

theorem flashback_grant_records (g : Game) (owner : Nat) (costIndex : Nat → Option Nat) :
    ((grantGraveyardFlashback owner costIndex).run g).ext extraGraveCastTag =
      g.ext extraGraveCastTag ++ flashbackGrantRows g owner costIndex := by
  simp [grantGraveyardFlashback, EffI.run]

theorem flashback_grant_targets (g : Game) (owner : Nat) (costIndex : Nat → Option Nat)
    (card : GO) (cost : Nat) (present : card ∈ g.objs)
    (graveyard : card.zone = .graveyard) (owned : card.owner = owner)
    (spell : (nrmP card card.p).nonperm = true)
    (indexed : costIndex (nrmP card card.p).name = some cost) :
    [Int.ofNat owner, Int.ofNat card.p.id, Int.ofNat cost, 1, Int.ofNat g.cleanups, 1] ∈
      ((grantGraveyardFlashback owner costIndex).run g).ext extraGraveCastTag := by
  rw [flashback_grant_records]
  apply List.mem_append_right
  apply List.mem_filterMap.mpr
  exact ⟨card, present, by simp [graveyard, owned, spell, indexed]⟩

/-- A selected flashback grant cannot pay for a permanent spell face. -/
theorem flashback_grant_rejects_permanent (g : Game) (owner card index : Nat)
    (grant : ExtraGraveCast) (o : GO)
    (entry : (activeExtraGraveCasts g owner card)[index]? = some grant)
    (flashback : grant.flashback = true)
    (found : objById g card = some o) (permanent : o.p.nonperm = false) :
    extraGraveCastByIndex g owner card index = none := by
  simp [extraGraveCastByIndex, entry, ExtraGraveCast.castable, flashback, found, permanent]

/-- 400.7g: the exile clause of a flashback permission follows the
fresh spell identity. It does not depend on the graveyard grant's duration. -/
theorem flashback_follows_spell (R : Rules) (g : Game) (player card name : Nat)
    (alt : Option Nat) (spent : Nat) (adds : List Nat)
    (flashback : gxOf R g player card name alt = some (player, card, true))
    (z : Zone) (cleanups : Nat) :
    let announced := castMark R false alt name g spent adds (gxOf R g player card name alt)
    exZ { announced with cleanups := cleanups } g.fresh z = .exile := by
  simp only [exZ, flashback, castMark_ext, cxMark, gyMark]
  simp

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 2, 0, {}⟩, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [],
      main := true, alts := fun _ => [⟨{}, 1, 0, {}⟩] }
  let front : SB.Perm :=
    { id := 1, ctrl := 0, name := 5, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.sorcery }
  let other : SB.Perm := { front with name := 6, ctype := 1 <<< SB.CT.artifact }
  let card : GO := { zone := .graveyard, p := front, nrm := some front, alt := [other], lay := Lay.mdfc }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let before : Game :=
    { objs := [card, { zone := .graveyard, p := { other with id := 2 } },
        { zone := .graveyard, p := { front with id := 3, ctrl := 1 }, owner := 1 },
        { zone := .hand, p := { front with id := 4 } }], pls := [player, player], fresh := 5 }
  let granted := (grantGraveyardFlashback 0 (fun _ => some 0)).run before
  let matchingRules := { rules with cost := fun _ => ⟨{}, 1, 0, {}⟩ }
  let samePrice := (grantFlashbackAtManaCost matchingRules 0 (fun _ => some 0)).run before
  let wrongPrice := (grantFlashbackAtManaCost rules 0 (fun _ => some 0)).run before
  let noManaCost := (grantFlashbackAtManaCost { matchingRules with noMC := fun _ => true }
    0 (fun _ => some 0)).run before
  let hybrid : Cost × Cost := (⟨{ u := 1 }, 0, 0, {}⟩, ⟨{ r := 1 }, 0, 0, {}⟩)
  let matchingHybrid := { matchingRules with hybridSymbols := fun _ _ => [hybrid] }
  let missingHybrid := { matchingHybrid with hybridSymbols := fun _ alt =>
    if alt.isNone then [hybrid] else [] }
  let wrongHybrid := { matchingHybrid with hybridSymbols := fun _ alt =>
    if alt.isNone then [hybrid] else [(hybrid.1, ⟨{ g := 1 }, 0, 0, {}⟩)] }
  let hybridGrants (R : Rules) :=
    extraGraveCastAt ((grantFlashbackAtManaCost R 0 (fun _ => some 0)).run before) 0 1 (some 0)
  let run (g : Game) (face cardId : Nat) :=
    let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := { g with faceCh := fun _ => face } }, active := 0, holder := 0, passes := 0 },
        pools := [{ c := 1 }, {}] } } }
    (fcstepF rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false start (.castC cardId 0 0 [] (some 0))).cc.c
  let cast := run granted 0 1
  extraGraveCastAt samePrice 0 1 (some 0) == some (some 0, true) &&
    (extraGraveCastAt wrongPrice 0 1 (some 0)).isNone &&
    (extraGraveCastAt noManaCost 0 1 (some 0)).isNone &&
    hybridGrants matchingHybrid == some (some 0, true) &&
    (hybridGrants missingHybrid).isNone && (hybridGrants wrongHybrid).isNone &&
    cast.ps.s.stack == [(5, 0)] && (cast.pools.head?).any (·.c == 0) &&
    exZ cast.ps.s.g 5 .graveyard == .exile &&
    (run granted 1 1).ps.s.g.fresh == 5 &&
    (run granted 0 2).ps.s.g.fresh == 5 &&
    (run (cleanupG granted) 0 1).ps.s.g.fresh == 5 &&
    (extraGraveCastRows granted 1 3).isEmpty && (extraGraveCastRows granted 0 4).isEmpty

#guard
  let left : SB.Perm :=
    { id := 1, ctrl := 0, name := 11, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.sorcery }
  let right := { left with name := 12 }
  let normal := { left with name := 10 }
  let split : GO :=
    { zone := .graveyard, p := normal, nrm := some normal, alt := [left, right], lay := Lay.fuse }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let before : Game := { objs := [split], pls := [player, player], fresh := 2 }
  let price (name : Nat) : Cost := ⟨{}, if name == 11 then 1 else 2, 0, {}⟩
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := price, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [],
      main := true, alts := fun name => [price name] }
  let granted := (grantFlashbackAtManaCost rules 0 (fun _ => some 0)).run before
  let run (g : Game) (half index mana : Nat) :=
    let selected := chooseGraveCast { g with faceCh := fun _ => half } 0 1 (.extra index)
    let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := selected }, active := 0, holder := 0, passes := 0 },
        pools := [{ c := mana }, {}] } } }
    (fcstepF rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false start (.castC 1 0 0 [] (some 0))).cc.c
  let leftCast := run granted 1 0 3
  let rightCast := run granted 2 1 3
  leftCast.ps.s.stack == [(2, 0)] && (leftCast.pools.head?).any (·.c == 2) &&
    (objById leftCast.ps.s.g 2).any (·.p.name == 11) &&
    rightCast.ps.s.stack == [(2, 0)] && (rightCast.pools.head?).any (·.c == 1) &&
    (objById rightCast.ps.s.g 2).any (·.p.name == 12) &&
    exZ leftCast.ps.s.g 2 .graveyard == .exile && exZ rightCast.ps.s.g 2 .graveyard == .exile &&
    (objById (leaveStack leftCast.ps.s 2 .hand).g 3).any (·.zone == .exile) &&
    (objById (leaveStack rightCast.ps.s 2 .graveyard).g 3).any (·.zone == .exile) &&
    (run granted 1 1 3).ps.s.stack.isEmpty && (run granted 2 0 3).ps.s.stack.isEmpty &&
    (run granted 2 1 1).ps.s.stack.isEmpty && (run granted 0 0 3).ps.s.stack.isEmpty &&
    (run (cleanupG granted) 2 1 3).ps.s.stack.isEmpty

end CR.FlashbackIS

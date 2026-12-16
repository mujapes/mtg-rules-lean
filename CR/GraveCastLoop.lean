import CR.GameValidAllP4
import CR.GameFlashback
/-!
# 601.3 casting from a graveyard by a card's own permission, on the loop (R35, GAPS 344)

* 601.3 "A player can begin to cast a spell only if a rule or effect allows that player to cast it";
  601.3e "If a rule or effect states that a spell can be cast only by paying an alternative cost ...".
* 702.34a flashback, 702.138a escape, 702.180a harmonize: "You may cast this card from your graveyard"
  for an alternative cost; 702.133a jump-start and 702.81a retrace: from the graveyard with an additional discard cost. Flashback, jump-start and harmonize add: "If the [...] cost was paid, exile
  this card instead of putting it anywhere else any time it would leave the stack."

On the loop: card data `Rules.gyc nm = some (alt, ex)` uses `none` for permissions with no prescribed cost; the castC input looks the card up on the board
`gyP` (its owner's permission row [pl, id] in Game.ext 10 added only when nothing else lets pl cast it),
checks any prescribed cost (`gyChoiceOK`), and as the cast goes through `castMark` records the row and,
for an exiling permission, the row [spell id] in Game.ext 11 that `leaveStack` reads (`exZ`).
For retrace and jump-start, `fcCastAct` pays the selected discard before collecting triggers.
A failed payment returns the original cast-loop state.
-/
namespace CR.GraveCastLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- Attach an additional fixed-cost permission to the current card
object. A later object created by a zone change has a different id. -/
def grantExtraGraveCast (g : Game) (owner card cost : Nat) (exile : Bool) (untilCleanup : Bool := false) : Game :=
  { g with ext := fun tag =>
      if tag = extraGraveCastTag then
        let base := [Int.ofNat owner, Int.ofNat card, Int.ofNat cost, Int.ofNat (if exile then 1 else 0)]
        g.ext tag ++ [if untilCleanup then base ++ [Int.ofNat g.cleanups] else base]
      else g.ext tag }

theorem grant_extra_grave_cast (g : Game) (owner card cost : Nat) (exile : Bool) (untilCleanup : Bool := false) :
    extraGraveCasts (grantExtraGraveCast g owner card cost exile untilCleanup) owner card =
      extraGraveCasts g owner card ++ [(cost, exile)] := by
  cases exile <;> cases untilCleanup <;>
    simp [extraGraveCasts, activeExtraGraveCasts, extraGraveCastRows, grantExtraGraveCast, List.filterMap_append, lsLive]

/-- An effect can grant the permission for this object, with an optional
end-of-turn duration. -/
def grantExtraGraveCastEffect (owner card cost : Nat) (exile : Bool) (untilCleanup : Bool := false) : EffI :=
  .book (fun g => grantExtraGraveCast g owner card cost exile untilCleanup)
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem grant_extra_grave_cast_expires (g : Game) (owner card cost : Nat) (exile : Bool) :
    extraGraveCasts (cleanupG ((grantExtraGraveCastEffect owner card cost exile true).run g)) owner card =
      extraGraveCasts (cleanupG g) owner card := by
  let after := cleanupG (grantExtraGraveCast g owner card cost exile true)
  change extraGraveCasts after owner card = extraGraveCasts (cleanupG g) owner card
  have rows : extraGraveCastRows after owner card =
      extraGraveCastRows (cleanupG g) owner card ++ [⟨cost, exile, (g.cleanups : Int), false, none⟩] := by
    cases exile <;> simp [after, extraGraveCastRows, grantExtraGraveCast, cleanupG, List.filterMap_append]
  have expired : lsLive after (g.cleanups : Int) = false := by
    have nonnegative : ¬ (g.cleanups : Int) < 0 := by omega
    have past : (g.cleanups : Int) ≠ (g.cleanups : Int) + 1 := by omega
    simp [after, lsLive, cleanupG, grantExtraGraveCast, nonnegative, past]
  unfold extraGraveCasts activeExtraGraveCasts
  rw [rows, List.filter_append]
  simp only [List.filter_cons, expired, Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil]
  rfl

theorem grant_extra_grave_cast_effect (g : Game) (owner card cost : Nat) (exile : Bool) :
    extraGraveCasts ((grantExtraGraveCastEffect owner card cost exile).run g) owner card =
      extraGraveCasts g owner card ++ [(cost, exile)] :=
  grant_extra_grave_cast g owner card cost exile false

inductive GraveCastSource where
  | printed
  | mayhem
  | extra (index : Nat)

def GraveCastSource.code : GraveCastSource → Int
  | .printed => -2
  | .mayhem => -1
  | .extra index => .ofNat index

/-- Record the caster's explicit choice for the current object. -/
def chooseGraveCast (g : Game) (owner card : Nat) (source : GraveCastSource) : Game :=
  { g with ext := fun tag =>
      if tag = graveCastChoiceTag then
        [.ofNat owner, .ofNat card, source.code, .ofNat g.cleanups] :: g.ext tag
      else g.ext tag }

theorem chosen_extra_grave_cast (g : Game) (owner card index : Nat) :
    graveCastChoice (chooseGraveCast g owner card (.extra index)) owner card =
      some [.ofNat owner, .ofNat card, .ofNat index] := by
  simp [graveCastChoice, chooseGraveCast, GraveCastSource.code]

theorem chosen_grave_cast_expires (g : Game) (owner card : Nat) (source : GraveCastSource) :
    graveCastChoice (cleanupG (chooseGraveCast g owner card source)) owner card =
      graveCastChoice (cleanupG g) owner card := by
  simp [graveCastChoice, chooseGraveCast, cleanupG]

theorem selected_extra_exile (R : Rules) (g : Game) (owner card name index cost : Nat)
    (exile : Bool) (used : gyUse R g owner card = true)
    (choice : graveCastChoice g owner card = some [.ofNat owner, .ofNat card, .ofNat index])
    (permission : extraGraveCastByIndex g owner card index = some (cost, exile)) :
    gyChoiceOK R g owner card name (some cost) = true ∧
      gxOf R g owner card name (some cost) = some (owner, card, exile) ∧
      graveDiscardRequired R g owner card name (some cost) = none := by
  have selected : gyPermissionAtCost R g owner card name (some cost) = some (some cost, exile) := by
    simp [gyPermissionAtCost, choice, selectedExtraGraveCast, permission]
  refine ⟨by simp [gyChoiceOK, used, selected], by simp [gxOf, used, selected], ?_⟩
  cases printed : R.gyc name with
  | none => simp [graveDiscardRequired, used, selected, printed, choice]
  | some p =>
    obtain ⟨cost, flag⟩ := p
    cases cost <;> simp [graveDiscardRequired, used, selected, printed, choice]

theorem selected_extra_wrong_cost (R : Rules) (g : Game) (owner card name index cost : Nat)
    (alt : Option Nat) (exile : Bool) (used : gyUse R g owner card = true)
    (choice : graveCastChoice g owner card = some [.ofNat owner, .ofNat card, .ofNat index])
    (permission : extraGraveCastByIndex g owner card index = some (cost, exile))
    (wrong : alt ≠ some cost) : gyChoiceOK R g owner card name alt = false := by
  simp [gyChoiceOK, gyPermissionAtCost, used, choice, selectedExtraGraveCast, permission, wrong]

/-- A Mayhem choice uses its receipt and keeps any printed discard
requirement and exile replacement out of this cast. -/
theorem chosen_mayhem_permission (R : Rules) (g : Game) (owner card name : Nat)
    (alt : Option Nat) (used : gyUse R g owner card = true)
    (choice : graveCastChoice g owner card = some [.ofNat owner, .ofNat card, -1])
    (receipt : mayhemPermission R g owner card name = some (alt, false)) :
    gyChoiceOK R g owner card name alt = true ∧
      gxOf R g owner card name alt = some (owner, card, false) ∧
      graveDiscardRequired R g owner card name alt = none := by
  simp [gyChoiceOK, gxOf, graveDiscardRequired, gyPermissionAtCost, used, choice, receipt]

/-- A costless Mayhem grant can cast the chosen face for its normal
cost or another permitted cost. A dedicated graveyard cost stays reserved. -/
theorem chosen_costless_mayhem (R : Rules) (g : Game) (owner card name : Nat)
    (alt : Option Nat) (used : gyUse R g owner card = true)
    (choice : graveCastChoice g owner card = some [.ofNat owner, .ofNat card, -1])
    (receipt : mayhemPermission R g owner card name = some (none, false))
    (mayhemCost : mayhemChoiceOK R name alt = true)
    (extraCost : extraGraveCastReserved g owner card alt = false)
    (printedCost : (R.gyc name).any (fun p => p.1.isSome && p.1 == alt) = false) :
    gyChoiceOK R g owner card name alt = true ∧
      gxOf R g owner card name alt = some (owner, card, false) := by
  cases alt <;> simp [gyChoiceOK, gxOf, gyPermissionAtCost, mayhemFlexibleCost, used, choice,
    receipt, mayhemCost, extraCost, printedCost] <;> exact ⟨none, Or.inr ⟨rfl, rfl⟩⟩

theorem chosen_mayhem_without_receipt (R : Rules) (g : Game) (owner card name : Nat)
    (alt : Option Nat) (used : gyUse R g owner card = true)
    (choice : graveCastChoice g owner card = some [.ofNat owner, .ofNat card, -1])
    (missing : mayhemPermission R g owner card name = none) :
    gyChoiceOK R g owner card name alt = false := by
  simp [gyChoiceOK, gyPermissionAtCost, mayhemFlexibleCost, used, choice, missing]

/-- The printed retrace or jump-start permission can be chosen even
when a Mayhem receipt offers the same mana-cost cast. -/
theorem chosen_printed_discard (R : Rules) (g : Game) (owner card name : Nat) (exile : Bool)
    (used : gyUse R g owner card = true)
    (choice : graveCastChoice g owner card = some [.ofNat owner, .ofNat card, -2])
    (printed : R.gyc name = some (none, exile)) :
    gyChoiceOK R g owner card name none = true ∧
      gxOf R g owner card name none = some (owner, card, exile) ∧
      graveDiscardRequired R g owner card name none = some (!exile) := by
  simp [gyChoiceOK, gxOf, graveDiscardRequired, gyPermissionAtCost, used, choice, printed, Option.filter]

/-- An additional permission alone can make the graveyard card
available through the normal cast finder. -/
theorem extra_grave_cast_used (R : Rules) (g : Game) (pl i : Nat) (o : GO)
    (found : g.objs.find? (fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl) = some o)
    (noOtherCast : findCast g pl i = none)
    (extra : extraGraveCasts g pl i = p :: ps) :
    gyUse R g pl i = true := by
  unfold gyUse gyObj
  rw [noOtherCast, found]
  have valid : (gyPermission R g pl i o.p.name).isSome = true := by
    cases printed : R.gyc o.p.name <;>
      cases mayhem : mayhemPermission R g pl i o.p.name <;>
        simp [gyPermission, printed, mayhem, extra]
  simp [valid]

/-- 601.3: a permission row of another board does not matter: casting looks at hand, free and lasting
permissions first, none of which read Game.ext -/
theorem findCast_ext (g : Game) (pl i : Nat) (e : Nat → List (List Int)) (h : findCast g pl i = none) :
    findCast { g with ext := e } pl i = findGyc { g with ext := e } pl i := by
  unfold findCast at h ⊢
  revert h
  show (match findHand g pl i with
      | some o => some o
      | none => match findFree g pl i with
        | some o => some o
        | none => match findLast g pl i with
          | some o => some o
          | none => findGyc g pl i) = none →
    (match findHand g pl i with
      | some o => some o
      | none => match findFree g pl i with
        | some o => some o
        | none => match findLast g pl i with
          | some o => some o
          | none => findGyc { g with ext := e } pl i) = findGyc { g with ext := e } pl i
  intro h
  cases h1 : findHand g pl i with
  | some o => rw [h1] at h; cases h
  | none =>
    rw [h1] at h; simp only at h ⊢
    cases h2 : findFree g pl i with
    | some o => rw [h2] at h; cases h
    | none =>
      rw [h2] at h; simp only at h ⊢
      cases h3 : findLast g pl i with
      | some o => rw [h3] at h; cases h
      | none => rfl

/-- 601.3 (702.34a ...): when the cast uses the card's own permission, the card it finds is that
graveyard card, owned by the caster, whose card data gives the permission -/
theorem perm_found (R : Rules) (g : Game) (pl i : Nat) (h : gyUse R g pl i = true) :
    ∃ o, findCast (gyP R g pl i) pl i = some o ∧ o.zone = .graveyard ∧ o.owner = pl ∧ o.p.id = i ∧
      (gyPermission R g pl i o.p.name).isSome = true := by
  have hu := h
  unfold gyUse at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hn, hs⟩ := h
  unfold gyObj at hs
  split at hs
  · rename_i o hf
    split at hs
    · rename_i hg
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      refine ⟨o, ?_, hp.1.2, hp.2, hp.1.1, hg⟩
      unfold gyP; rw [if_pos hu, findCast_ext g pl i _ hn]
      unfold findGyc gycFor; rw [if_pos (by simp)]
      exact hf
    · cases hs
  · cases hs

/-- without the permission (or when something else already lets pl cast it) the board is unchanged -/
theorem perm_unused (R : Rules) (g : Game) (pl i : Nat) (h : gyUse R g pl i = false) : gyP R g pl i = g := by
  unfold gyP; rw [if_neg (by simp [h])]

/-- 601.3: a card with no graveyard permission is never found in a graveyard by its own permission -/
theorem no_perm (R : Rules) (g : Game) (pl i : Nat) (o : GO)
    (ho : g.objs.find? (fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl) = some o)
    (hn : gyPermission R g pl i o.p.name = none) : gyUse R g pl i = false := by
  unfold gyUse gyObj; rw [ho]; simp [hn]

/-- 601.3: without a permission row the plain cast (Move.cast, which pays the mana cost) never finds a
card in a graveyard through the graveyard permission: the row is written only by a castC that uses it -/
theorem no_row (g : Game) (pl i : Nat) (h : gycFor g pl i = false) : findGyc g pl i = none := by
  unfold findGyc; rw [if_neg (by simp [h])]

/-- 601.3e/118.9a: when the permission prescribes an alternative cost,
the announced cost must match it unless another permission applies. -/
theorem gy_alt (R : Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat) (j : Nat) (exile : Bool)
    (hu : gyUse R g pl i = true) (hp : R.gyc nm = some (some j, exile))
    (noMayhem : mayhemPermission R g pl i nm = none)
    (noExtra : extraGraveCastAt g pl i alt = none)
    (automatic : graveCastChoice g pl i = none) :
    gyChoiceOK R g pl i nm alt = true ↔ alt = some j := by
  by_cases cost : alt = some j
  · subst alt
    simp [gyChoiceOK, hu, gyPermissionAtCost, automatic, hp]
  · simp [gyChoiceOK, hu, gyPermissionAtCost, automatic, hp, noMayhem, noExtra, cost, Ne.symm cost, mayhemFlexibleCost]

/-- Retrace and jump-start do not prescribe a particular mana payment.
The ordinary cost legality check still applies to the announced cost. -/
theorem gy_no_prescribed_cost (R : Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat) (exile : Bool)
    (hu : gyUse R g pl i = true) (hp : R.gyc nm = some (none, exile))
    (notReserved : mayhemChoiceOK R nm alt = true)
    (ordinary : extraGraveCastReserved g pl i alt = false)
    (automatic : graveCastChoice g pl i = none) :
    gyChoiceOK R g pl i nm alt = true := by
  cases alt with
  | none => simp [gyChoiceOK, hu, gyPermissionAtCost, automatic, hp]
  | some j =>
    cases extra : extraGraveCastAt g pl i (some j) <;>
      cases mayhem : (mayhemPermission R g pl i nm).filter (fun p => p.1 == some j) <;>
        simp [gyChoiceOK, hu, gyPermissionAtCost, automatic, hp, mayhem, extra, notReserved, ordinary]

/-- 702.34a: the graveyard alternative cost (a flashback cost) is not a way to cast the card from
anywhere else -/
theorem gy_alt_only_there (R : Rules) (g : Game) (pl i nm j : Nat) (b : Bool)
    (hu : gyUse R g pl i = false) (hp : R.gyc nm = some (some j, b)) :
    gyChoiceOK R g pl i nm (some j) = false := by
  unfold gyChoiceOK; rw [if_neg (by simp [hu]), hp]; simp

/-- the cast records (caster, card, exile?) exactly when it uses the permission -/
theorem gx_some (R : Rules) (g : Game) (pl i nm : Nat) (a : Option Nat) (ex : Bool) (hu : gyUse R g pl i = true)
    (hp : R.gyc nm = some (a, ex)) (automatic : graveCastChoice g pl i = none) : gxOf R g pl i nm a = some (pl, i, ex) := by
  simp [gxOf, hu, gyPermissionAtCost, automatic, hp]

theorem gx_none (R : Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat) (hu : gyUse R g pl i = false) : gxOf R g pl i nm alt = none := by
  unfold gxOf; rw [if_neg (by simp [hu])]

/-- the marks: an exiling permission records the spell about to get id g.fresh in Game.ext 11 -/
theorem mark_exile_row (pl i : Nat) (g : Game) :
    (gyMark (some (pl, i, true)) g).ext 11 = g.ext 11 ++ [[Int.ofNat g.fresh]] := by
  simp [gyMark]

/-- a permission that does not exile (escape, retrace) records no exile row -/
theorem mark_no_exile (pl i : Nat) (g : Game) : (gyMark (some (pl, i, false)) g).ext 11 = g.ext 11 := by
  simp [gyMark]

theorem mark_perm_row (pl i : Nat) (ex : Bool) (g : Game) :
    (gyMark (some (pl, i, ex)) g).ext 10 = g.ext 10 ++ [[Int.ofNat pl, Int.ofNat i]] := by
  simp [gyMark]

/-- the cast.s marks keep the exile rows the permission marked (the other marks do not touch Game.ext;
R36: the card-data rows Rules.castExt are added on top) -/
theorem castMark_ext (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat) (ad : List Nat)
    (gx : Option (Nat × Nat × Bool)) :
    (castMark R fd alt nm g sp ad gx).ext = (cxMark (R.castExt nm alt g.fresh) (gyMark gx g)).ext := by
  suffices hi : (adMark ad <| spMark sp (altMark alt (gyMark gx (if fd then fdMark R nm g else g)))).ext = (gyMark gx g).ext by
    show (cxMark _ _).ext = _; simp only [cxMark, hi]
  have e : (if fd then fdMark R nm g else g).ext = g.ext ∧ (if fd then fdMark R nm g else g).fresh = g.fresh := by
    split
    · unfold fdMark; split
      · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  unfold spMark adMark
  cases gx with
  | none => cases alt <;> exact e.1
  | some p =>
    obtain ⟨a, b, c⟩ := p
    have k : ∀ G : Game, G.ext = g.ext → G.fresh = g.fresh → (gyMark (some (a, b, c)) G).ext = (gyMark (some (a, b, c)) g).ext := by
      intro G h1 h2; simp only [gyMark, h1, h2]
    cases alt <;> exact k _ e.1 e.2

/-- R36: rows of other tags than t leave tag t as it was -/
theorem cxMark_other (rows : List (Nat × List Int)) (G : Game) (t : Nat) (h : ∀ r ∈ rows, r.1 ≠ t) :
    (cxMark rows G).ext t = G.ext t := by
  have : rows.filter (·.1 == t) = [] := List.filter_eq_nil_iff.mpr (fun r hr => by simpa using h r hr)
  simp [cxMark, this]

/-- 702.34a "exile this card instead of putting it anywhere else any time it would leave the stack":
a spell with the exile row leaves the stack for exile, whatever zone it was going to (resolution,
countering, a return to hand) -/
theorem exiled_instead (s : WG) (t : Nat) (z : Zone) (o : GO)
    (hr : (s.g.ext 11).any (· == [Int.ofNat t]) = true)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hn : ∀ r ∈ ReplGame.rows s.g, r.applies (.move t .stack .exile {}) = false) :
    Event.zone t s.g.fresh .stack .exile ∈ (leaveStack s t z).g.evs ∧
    ∃ x ∈ (leaveStack s t z).g.objs, x.zone = .exile ∧ x.p.id = s.g.fresh := by
  have hz : exZ s.g t z = .exile := by unfold exZ; rw [if_pos hr]
  rw [leaveStack_norow s t z (by rw [hz]; exact hn)]; unfold leaveRaw; simp only; rw [hz]
  unfold moveStackObj; rw [hf]
  refine ⟨by simp [stack_move_has_zone], _, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_⟩
  exact ((entCopyZ_id _ _ _ _).trans (entS_id _ _ _ _)).trans (entO_id _ _ _ _)

/-- every other spell leaves the stack for the zone it was going to -/
theorem plain_leave (s : WG) (t : Nat) (z : Zone) (hr : (s.g.ext 11).any (· == [Int.ofNat t]) = false)
    (hn : ∀ r ∈ ReplGame.rows s.g, r.applies (.move t .stack z {}) = false) :
    (leaveStack s t z).g = moveStackObj s.g t z := by
  rw [leaveStack_norow s t z (by rw [exZ_plain _ _ _ hr]; exact hn)]; unfold leaveRaw; simp only; rw [exZ_plain _ _ _ hr]


/-- GAPS 306-style connection: the loop's exile-instead destination is the standalone machine's
702.34a replacement (CR/GameFlashback.fbDest) with "cast with flashback" read from the exile row -/
theorem exZ_is_fbDest (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) :
    exZ g t z = Gm.fbDest ((g.ext 11).any (· == [Int.ofNat t])) z := by
  unfold exZ Gm.fbDest
  cases h : (g.ext 11).any (· == [Int.ofNat t])
  · simp
  · simp [hz]

/-- 702.187a–b: with no competing permission, the current-turn receipt
for this graveyard object enables its announced mayhem cost. It does not
add the flashback exile replacement. -/
theorem mayhem_cast_permission (R : Rules) (g : Game) (pl i : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == i && x.zone == .graveyard && x.owner == pl) = some o)
    (noOtherCast : findCast g pl i = none) (noOtherAbility : R.gyc o.p.name = none)
    (nonland : R.isLand o.p.name = false) (mayhem : mayhemCastOffer R g i o.p.name = some cost)
    (discarded : wasDiscardedThisTurn g pl i = true)
    (automatic : graveCastChoice g pl i = none) :
    findCast (gyP R g pl i) pl i = some o ∧
    gyChoiceOK R g pl i o.p.name cost = true ∧ gxOf R g pl i o.p.name cost = some (pl, i, false) := by
  have permission : gyPermission R g pl i o.p.name = some (cost, false) := by
    simp [gyPermission, mayhemPermission, noOtherAbility, nonland, mayhem, discarded]
  have used : gyUse R g pl i = true := by
    simp [gyUse, gyObj, noOtherCast, found, permission]
  refine ⟨?_, ?_, ?_⟩
  · unfold gyP
    rw [if_pos used, findCast_ext g pl i _ noOtherCast]
    unfold findGyc gycFor
    rw [if_pos (by simp)]
    exact found
  · simp [gyChoiceOK, gyPermissionAtCost, automatic, mayhemPermission, used, noOtherAbility, nonland, mayhem, discarded]
  · simp [gxOf, gyPermissionAtCost, automatic, mayhemPermission, used, noOtherAbility, nonland, mayhem, discarded]

/-- A distinct Mayhem cost selects Mayhem even if the card has an
exiling permission for another cost. -/
theorem mayhem_cost_selects_permission (R : Rules) (g : Game) (pl i nm : Nat) (a b : Option Nat)
    (used : gyUse R g pl i = true) (other : R.gyc nm = some (a, true)) (distinct : a ≠ b)
    (mayhem : mayhemPermission R g pl i nm = some (b, false))
    (automatic : graveCastChoice g pl i = none) :
    gyChoiceOK R g pl i nm b = true ∧ gxOf R g pl i nm b = some (pl, i, false) := by
  simp [gyChoiceOK, gxOf, used, gyPermissionAtCost, automatic, other, distinct, mayhem]

/-- A matching card name alone never supplies mayhem permission. -/
theorem mayhem_without_receipt (R : Rules) (g : Game) (pl i : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == i && x.zone == .graveyard && x.owner == pl) = some o)
    (noExtra : extraGraveCasts g pl i = [])
    (noOtherAbility : R.gyc o.p.name = none)
    (missing : wasDiscardedThisTurn g pl i = false) : gyUse R g pl i = false := by
  apply no_perm R g pl i o found
  simp [gyPermission, mayhemPermission, noOtherAbility, missing, noExtra]

end CR.GraveCastLoop

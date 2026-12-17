import CR.NthResolutionTrigger
import CR.KwSneak
import CR.ReplGame
import CR.GameValidStack
import CR.GameLand
import CR.DayNightPrev
import CR.Divide
import CR.Dig
import CR.GameValidAllP1
import CR.GameValidAllP2
import CR.GameValidAllP3
import CR.KwCompleatedLoop
import CR.KwImpendingLoop
import CR.CostReduce
-- part 4 of CR.GameValidAll (lines 818-1110 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- 601.2b: an alternative cost the card offers (at most one: it is a single choice), additional
costs the card offers, each nonrepeatable cost chosen at most once -/
def costChoiceOK (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) : Bool :=
  (match alt with | some j => decide (j < (R.alts nm).length) | none => true) &&
  adds.all (fun j => decide (j < (R.adds nm).length)) &&
  (adds.filter fun j => !R.repeatAdd nm j).Nodup

/-- 601.2b (R30, GAPS 336 (2)): an alternative cost whose availability depends on the game (spectacle 702.137a
"if an opponent lost life this turn", ...) is offered only when its condition holds now for the caster -/
def altGate (R : Rules) (g : Game) (pl nm : Nat) : Option Nat → Bool
  | none => true
  | some j => R.altOK g pl nm j

/-- 601.2d: a spell that divides an amount (Rules.divs, 0 = none) needs a legal division over its
targets; one that doesn't divides nothing -/
def divChoiceOK (R : Rules) (nm md : Nat) (tg : List Tgt) (dv : List Nat) : Bool :=
  if R.divs nm md == 0 then dv.isEmpty else Divide.divOK (R.divs nm md) tg.length dv

def costPlus (a b : Cost) : Cost :=
  ⟨a.colored.add b.colored, a.generic + b.generic, a.snowS + b.snowS, a.phy.add b.phy⟩

/-- 601.2f: the base (mana cost or the chosen alternative cost) plus every chosen additional cost -/
def costA (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) : Nat → Cost :=
  fun n => if n = nm then
      adds.foldl (fun c j => costPlus c ((R.adds nm).getD j { colored := {}, generic := 0 }))
        (match alt with | some j => (R.alts nm).getD j (R.cost n) | none => R.cost n)
    else R.cost n

/-- 601.2f + 107.3: the total cost with X = x (each {X} adds x generic) -/
def costX (R : Rules) (nm x : Nat) : Nat → Cost :=
  fun n => if n = nm then { R.cost n with generic := (R.cost n).generic + x * R.xs n } else R.cost n

/-! ## 608.2g casting during a resolution: who casts, what it costs -/

/-- The zone and holder identify a card for caster selection. Changing the
card's face does not change either. -/
def castIdentity (g : Game) (i : Nat) : Option (Zone × Nat) :=
  (objById g i).map (fun o => (o.zone, holderOf o))

def castPlFromZone (g : Game) (holder i : Nat) (id : Option (Zone × Nat))
    (prepared : Nat → Bool := fun _ => false) : Nat :=
  match id with
  | some (.exile, _) =>
    let permitted := fun pl => (lastFor g pl i && laterOK g i) || adventureFor g pl i || prepared pl
    if permitted holder then holder
    else ((mates g holder).find? (fun pl => seatAllowed g holder pl && permitted pl)).getD holder
  | some (_, owner) => if seatAllowed g holder owner then owner else holder
  | none => holder

/-- A free cast uses its designated caster. Otherwise an ordinary cast uses
the priority holder, and a Giant cast can use a teammate entitled to the card. -/
def castPl (g : Game) (holder i : Nat) : Nat :=
  match g.fcast.find? (fun f => f.2.1 == i) with
  | some f => f.1
  | none => if teamTurns g then
      castPlFromZone g holder i (castIdentity g i) (fun player => preparedFor g player i)
    else holder

def zeroCost : Cost := { colored := {}, generic := 0 }

/-- 118.9 + 601.2f: "without paying its mana cost" is an alternative cost of nothing; additional
costs chosen are still added (118.9d) -/
def costFree (R : Rules) (nm : Nat) (adds : List Nat) : Nat → Cost :=
  fun n => if n = nm then adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) zeroCost else R.cost n

/-- the cost rule of a castC input: free cast (608.2g) or the normal total cost (601.2f) -/
def costCast (R : Rules) (fr : Bool) (nm : Nat) (alt : Option Nat) (adds : List Nat) : Nat → Cost :=
  if fr then costFree R nm adds else costA R nm alt adds

/-- 118.9a: a free cast already uses its one alternative cost; 107.3b: X is 0 -/
def freeChoiceOK (fr : Bool) (x : Nat) (alt : Option Nat) : Bool := !fr || (alt.isNone && x == 0)


/-! ## 701.65a (R31, GAPS 324): casting under a lasting permission (Game.lcast) -/

/-- the cost a lasting permission names for pl casting object i -/
def lcOf (g : Game) (pl i : Nat) : Option Cost := (g.lcast.find? (fun f => f.1 == pl && f.2.1 == i)).map (·.2.2)

/-- 701.65a/118.9: under a lasting permission the spell costs the permission's cost rather than its
mana cost, plus the additional costs chosen (601.2f); a free cast now (608.2g) is not changed -/
def costLast (R : Rules) (g : Game) (pl i nm : Nat) (fr : Bool) (adds : List Nat) (base : Nat → Cost) : Nat → Cost :=
  match lcOf g pl i with
  | some k => if fr then base else fun n => if n = nm then adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) k else base n
  | none => base

def normalResolutionCostTag : Nat := 219

/-- An immediate permission can offer normal payment while still allowing
a cast during resolution. The row is scoped to the offered object and seat. -/
def normalResolutionCost (g : Game) (player card : Nat) : Bool :=
  (g.ext normalResolutionCostTag).contains [(player : Int), (card : Int)]

def freePriceFor (g : Game) (player card : Nat) : Bool :=
  freeFor g player card && !normalResolutionCost g player card

/-- 118.9a/107.3b: a cast under a free or lasting permission uses no other alternative cost, X = 0,
and is not cast face down -/
def frL (g : Game) (pl i : Nat) : Bool := freePriceFor g pl i || lastFor g pl i

/-- 702.170d (R31): a lasting permission restricted to sorcery timing makes that spell's timing a
sorcery's (main phase, empty stack, 307.1) for this cast -/
def sorcL (g : Game) (pl i nm : Nat) (base : Nat → Bool) : Nat → Bool :=
  fun n => if n = nm ∧ lastFor g pl i = true ∧ lastSorc g i = true then true else base n
/-! ## 708.4 / 702.37c / 702.168c casting face down (R27, GAPS 315) -/

/-- 702.37c/702.168c: a face-down spell costs {3} instead of its mana cost -/
def fdCost : Cost := { colored := {}, generic := 3 }

/-- the cost rule of a face-down cast: {3} plus the additional costs chosen (601.2f) -/
def costFD (R : Rules) (nm : Nat) (adds : List Nat) : Nat → Cost :=
  fun n => if n = nm then adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) fdCost else R.cost n

/-- the cost rule of a castC input with the face-down flag -/
def costCastF (R : Rules) (fd fr : Bool) (nm : Nat) (alt : Option Nat) (adds : List Nat) : Nat → Cost :=
  if fd then costFD R nm adds else costCast R fr nm alt adds

/-- 708.4/702.37c: only a card with a face-down profile (morph, megamorph, disguise: card data) may
be cast face down; paying {3} is itself the alternative way of casting (118.9a: no other
alternative cost, not "without paying its mana cost"); 107.3b: no X -/
def fdChoiceOK (R : Rules) (fd fr : Bool) (nm x : Nat) (alt : Option Nat) : Bool :=
  !fd || ((R.fdProf nm).isSome && !fr && alt.isNone && x == 0)

/-- 708.4: the spell (the next object, id g.fresh) is face down with the card's profile and its
keyword parameters (Game.down, Game.dkwp) -/
def fdMark (R : Rules) (nm : Nat) (g : Game) : Game :=
  match R.fdProf nm with
  | some prof => if g.down.any (·.1 == g.fresh) then g
      else { g with down := (g.fresh, prof) :: g.down, dkwp := (g.fresh, R.fdKps nm) :: g.dkwp }
  | none => g

theorem fdMark_objs (R : Rules) (nm : Nat) (g : Game) : (fdMark R nm g).objs = g.objs ∧ (fdMark R nm g).fresh = g.fresh := by
  unfold fdMark; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem fdMark_ok (R : Rules) (nm : Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (fdMark R nm c.ps.s.g) c) ∧ Valid₆ (setGame (fdMark R nm c.ps.s.g) c).ps.s := by
  have e := fdMark_objs R nm c.ps.s.g
  refine ⟨setGame_inv _ c h (congrArg (List.map _) e.1) e.2 (congrArg (List.map _) e.1), v6_of_back c.ps.s _ (keeps_of_map _ _ (congrArg (List.map _) e.1).symm) (fun x hx _ => hx) h6⟩

/-- 601.2b (R30, GAPS 336): the alternative cost chosen for the spell about to get id g.fresh -/
def altMark : Option Nat → Game → Game
  | none, g => g
  | some j, g => { g with altp := (g.fresh, j) :: g.altp }

/-! ## 601.3 (R35, GAPS 344): casting a card from its owner's graveyard under its own permission -/

/-- The front-face Mayhem price for a proposed different spell face. -/
def modalMayhemPrice (R : Rules) (o : GO) : Option (Nat × Cost) :=
  let front := graveAbilityName o
  if o.lay == Lay.mdfc && front != o.p.name then do
    let index ← (R.mayhem front).join
    let cost ← (R.alts front)[index]?
    some (index, cost)
  else none

/-- Mayhem comes from the modal card's front face. The cast rules
assign its price an unused cost index on the proposed spell face. -/
def mayhemCastOffer (R : Rules) (g : Game) (i nm : Nat) : Option (Option Nat) :=
  match objById g i with
  | some o =>
    if o.lay == Lay.mdfc then
      match R.mayhem (graveAbilityName o) with
      | some none => some none
      | some (some cost) =>
        if nm == graveAbilityName o then some (some cost)
        else (modalMayhemPrice R o).map fun _ => some ((R.mayhem nm).join.getD cost)
      | none => none
    else R.mayhem nm
  | none => R.mayhem nm

/-- A discard receipt supplies a spell permission without an exile
replacement. The graveyard finder checks the card's zone and owner. -/
def mayhemPermission (R : Rules) (g : Game) (pl i nm : Nat) : Option (Option Nat × Bool) :=
  if !R.isLand nm && wasDiscardedThisTurn g pl i then (mayhemCastOffer R g i nm).map (·, false) else none

def extraGraveCastTag : Nat := 211

structure ExtraGraveCast where
  cost : Nat
  exile : Bool
  stamp : Int
  flashback : Bool := false
  faceName : Option Nat := none

/-- A permission row names the owner, card id, cost index and exile
flag. A fifth field can restrict it to the current cleanup count. A
sixth field of 1 marks a temporary flashback grant. An optional
seventh field restricts the grant to the named spell face. -/
def extraGraveCastRows (g : Game) (pl i : Nat) : List ExtraGraveCast :=
  (g.ext extraGraveCastTag).filterMap fun row =>
    match row with
    | [.ofNat owner, .ofNat card, .ofNat cost, .ofNat exile] =>
      if owner == pl && card == i && exile <= 1 then some ⟨cost, exile == 1, -1, false, none⟩ else none
    | [.ofNat owner, .ofNat card, .ofNat cost, .ofNat exile, .ofNat stamp] =>
      if owner == pl && card == i && exile <= 1 then some ⟨cost, exile == 1, Int.ofNat stamp, false, none⟩ else none
    | [.ofNat owner, .ofNat card, .ofNat cost, 1, .ofNat stamp, 1] =>
      if owner == pl && card == i then some ⟨cost, true, Int.ofNat stamp, true, none⟩ else none
    | [.ofNat owner, .ofNat card, .ofNat cost, 1, .ofNat stamp, 1, .ofNat face] =>
      if owner == pl && card == i then some ⟨cost, true, Int.ofNat stamp, true, some face⟩ else none
    | _ => none

def activeExtraGraveCasts (g : Game) (pl i : Nat) : List ExtraGraveCast :=
  (extraGraveCastRows g pl i).filter fun permission => lsLive g permission.stamp

def extraGraveCasts (g : Game) (pl i : Nat) : List (Nat × Bool) :=
  (activeExtraGraveCasts g pl i).map fun permission => (permission.cost, permission.exile)

def ExtraGraveCast.castable (g : Game) (i : Nat) (permission : ExtraGraveCast) : Bool :=
  !permission.flashback || (objById g i).any fun o =>
    o.p.nonperm && (permission.faceName.all (· == o.p.name))

def extraGraveCastByIndex (g : Game) (pl i index : Nat) : Option (Nat × Bool) :=
  (((activeExtraGraveCasts g pl i)[index]?).filter (ExtraGraveCast.castable g i)).map fun permission =>
    (permission.cost, permission.exile)

/-- A dedicated grant cost stays reserved after the grant expires. -/
def extraGraveCastReserved (g : Game) (pl i : Nat) (alt : Option Nat) : Bool :=
  alt.any fun cost => (extraGraveCastRows g pl i).any (·.cost == cost)

def extraGraveCastAt (g : Game) (pl i : Nat) (alt : Option Nat) : Option (Option Nat × Bool) :=
  alt.bind fun j =>
    ((activeExtraGraveCasts g pl i).find? (fun p => p.cost == j && p.castable g i)).map
      fun p => (some p.cost, p.exile)

def gyPermission (R : Rules) (g : Game) (pl i nm : Nat) : Option (Option Nat × Bool) :=
  (R.gyc nm).orElse fun _ => (mayhemPermission R g pl i nm).orElse fun _ =>
    (extraGraveCasts g pl i).head?.map fun p => (some p.1, p.2)

def mayhemChoiceOK (R : Rules) (nm : Nat) (alt : Option Nat) : Bool :=
  match R.mayhem nm with
  | some (some j) => alt != some j
  | _ => true

def graveCastChoiceTag : Nat := 212

/-- Choose the graveyard permission for this cast. The row is
[owner, card id, source]. Printed is -2, Mayhem is -1, and a nonnegative
source is the index of an additional fixed-cost permission. -/
def graveCastChoice (g : Game) (pl i : Nat) : Option (List Int) :=
  ((g.ext graveCastChoiceTag).find? fun row =>
    row.take 2 == [Int.ofNat pl, Int.ofNat i] &&
      (match row with
       | [_, _, _, .ofNat stamp] => stamp == g.cleanups
       | _ => true)).map fun row =>
         match row with
         | [owner, card, source, .ofNat _] => [owner, card, source]
         | _ => row

def selectedExtraGraveCast (g : Game) (pl i : Nat) (alt : Option Nat) : List Int → Option (Option Nat × Bool)
  | [_, _, .ofNat index] => do
    let (cost, exile) ← extraGraveCastByIndex g pl i index
    if alt == some cost then some (some cost, exile) else none
  | _ => none

/-- Costless Mayhem permits otherwise legal costs. Fixed-cost
permissions retain their own reserved indices. -/
def mayhemFlexibleCost (R : Rules) (g : Game) (pl i nm : Nat)
    (alt : Option Nat) : Option (Option Nat × Bool) :=
  (mayhemPermission R g pl i nm).filter fun p =>
    p.1.isNone && mayhemChoiceOK R nm alt && !extraGraveCastReserved g pl i alt &&
      !(R.gyc nm).any (fun q => q.1.isSome && q.1 == alt)

/-- A graveyard permission with no prescribed cost can use another
available cost. A matching permission with a prescribed cost takes
precedence over that permission's fallback. -/
def gyPermissionAtCost (R : Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat) : Option (Option Nat × Bool) :=
  match graveCastChoice g pl i with
  | some [_, _, -2] =>
    (R.gyc nm).filter (fun p => p.1 == alt || (p.1.isNone && mayhemChoiceOK R nm alt && !extraGraveCastReserved g pl i alt))
  | some [_, _, -1] =>
    ((mayhemPermission R g pl i nm).filter (fun p => p.1 == alt)).orElse
      fun _ => mayhemFlexibleCost R g pl i nm alt
  | some row => selectedExtraGraveCast g pl i alt row
  | none =>
    ((R.gyc nm).filter (fun permission => permission.1 == alt)).orElse fun _ =>
      ((mayhemPermission R g pl i nm).filter (fun permission => permission.1 == alt)).orElse fun _ =>
        (extraGraveCastAt g pl i alt).orElse fun _ =>
          ((R.gyc nm).filter (fun permission =>
            permission.1.isNone && mayhemChoiceOK R nm alt && !extraGraveCastReserved g pl i alt)).orElse
            fun _ => mayhemFlexibleCost R g pl i nm alt

@[simp] theorem gyPermission_of_gyc (R : Rules) (g : Game) (pl i nm : Nat)
    (permission : Option Nat × Bool) (h : R.gyc nm = some permission) :
    gyPermission R g pl i nm = some permission := by
  simp [gyPermission, h]

/-- the graveyard card pl owns with id i, if its card data gives it a graveyard permission (Rules.gyc) -/
def gyObj (R : Rules) (g : Game) (pl i : Nat) : Option GO :=
  match g.objs.find? (fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl) with
  | some o => if (gyPermission R g pl i o.p.name).isSome then some o else none
  | none => none

/-- the cast uses the card's own graveyard permission: nothing else lets pl cast it (hand, free or
lasting permission, an earlier row) and the card has one -/
def gyUse (R : Rules) (g : Game) (pl i : Nat) : Bool := (findCast g pl i).isNone && (gyObj R g pl i).isSome

/-- the board the cast is looked up and tried on: with the permission row [pl, i] (Game.ext 10) when it is used -/
def gyP (R : Rules) (g : Game) (pl i : Nat) : Game :=
  if gyUse R g pl i then { g with ext := fun t => if t = 10 then g.ext 10 ++ [[Int.ofNat pl, Int.ofNat i]] else g.ext t } else g

/-- 601.3/118.9a: under the permission the spell is cast for the permission's alternative cost (none = its
mana cost), and that cost is offered only there (a flashback cost is not a way to cast it from the hand) -/
def gyChoiceOK (R : Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat) : Bool :=
  if gyUse R g pl i then (gyPermissionAtCost R g pl i nm alt).isSome
  else ((match R.gyc nm with | some (some j, _) => alt != some j | _ => true) && mayhemChoiceOK R nm alt) &&
    !extraGraveCastReserved g pl i alt

/-- what the cast records when it goes through: (caster, card id, exile it instead?) -/
def gxOf (R : Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat) : Option (Nat × Nat × Bool) :=
  if gyUse R g pl i then (gyPermissionAtCost R g pl i nm alt).map (fun p => (pl, i, p.2)) else none

/-- the marks: the permission row (Game.ext 10) and, for an "exile it instead" permission, the row
[spell id] (Game.ext 11, the spell about to get id g.fresh) read by GameValidStack.exZ -/
def gyMark : Option (Nat × Nat × Bool) → Game → Game
  | none, g => g
  | some (pl, i, ex), g => { g with ext := fun t => if t = 10 then g.ext 10 ++ [[Int.ofNat pl, Int.ofNat i]]
      else if t = 11 ∧ ex = true then g.ext 11 ++ [[Int.ofNat g.fresh]] else g.ext t }

theorem gyP_objs (R : Rules) (g : Game) (pl i : Nat) : (gyP R g pl i).objs = g.objs ∧ (gyP R g pl i).fresh = g.fresh := by
  unfold gyP; split <;> exact ⟨rfl, rfl⟩

theorem gyP_of_found (R : Rules) (g : Game) (pl i : Nat) (o : GO) (h : findCast g pl i = some o) : gyP R g pl i = g := by
  unfold gyP gyUse; rw [h]; rfl

theorem gyMark_objs (x : Option (Nat × Nat × Bool)) (g : Game) : (gyMark x g).objs = g.objs ∧ (gyMark x g).fresh = g.fresh := by
  cases x with
  | none => exact ⟨rfl, rfl⟩
  | some p => exact ⟨rfl, rfl⟩

/-- 601.2h (R30, GAPS 340): the total amount of mana a cost takes (colored, generic and {S} symbols) -/
def costSpent (k : Cost) : Nat := k.colored.total + k.generic + k.snowS

/-- 601.2h (R30): the amount spent on the spell about to get id g.fresh -/
def spMark (sp : Nat) (g : Game) : Game := { g with spent := (g.fresh, sp) :: g.spent }

/-- 601.2b (R30): the additional costs paid for the spell about to get id g.fresh -/
def adMark (ad : List Nat) (g : Game) : Game := { g with addp := (g.fresh, ad) :: g.addp }

/-- R36: add extension-store rows (tag, row) -/
def cxMark (rows : List (Nat × List Int)) (g : Game) : Game :=
  { g with ext := fun t => g.ext t ++ (rows.filter (·.1 == t)).map (·.2) }

/-- the cast.s marks: face down (708.4), the alternative cost paid (601.2b), the mana spent (601.2h),
R36: the card-data rows of the cast (Rules.castExt), keyed by the spell id g.fresh -/
def castMark (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat := 0) (ad : List Nat := []) (gx : Option (Nat × Nat × Bool) := none) : Game :=
  cxMark (R.castExt nm alt g.fresh) <| adMark ad <| spMark sp (altMark alt (gyMark gx (if fd then fdMark R nm g else g)))

theorem castMark_objs (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat := 0) (ad : List Nat := []) (gx : Option (Nat × Nat × Bool) := none) :
    (castMark R fd alt nm g sp ad gx).objs = g.objs ∧ (castMark R fd alt nm g sp ad gx).fresh = g.fresh := by
  have e0 : (if fd then fdMark R nm g else g).objs = g.objs ∧ (if fd then fdMark R nm g else g).fresh = g.fresh := by
    split
    · exact fdMark_objs R nm g
    · exact ⟨rfl, rfl⟩
  have e1 := gyMark_objs gx (if fd then fdMark R nm g else g)
  have e : (gyMark gx (if fd then fdMark R nm g else g)).objs = g.objs ∧ (gyMark gx (if fd then fdMark R nm g else g)).fresh = g.fresh :=
    ⟨e1.1.trans e0.1, e1.2.trans e0.2⟩
  unfold castMark cxMark spMark adMark; cases alt
  · exact e
  · exact e

theorem castMark_shape (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat := 0) (ad : List Nat := []) (gx : Option (Nat × Nat × Bool) := none) :
    ∃ d k q t u x, castMark R fd alt nm g sp ad gx = { g with down := d, dkwp := k, altp := q, spent := t, addp := u, ext := x } := by
  -- R36: the inner marks first (as before R36), then the card-data rows (cxMark) only touch ext
  have hin : ∃ d k q t u x, (adMark ad <| spMark sp (altMark alt (gyMark gx (if fd then fdMark R nm g else g)))) =
      { g with down := d, dkwp := k, altp := q, spent := t, addp := u, ext := x } := by
    unfold spMark adMark
    have e : ∃ d k, (if fd then fdMark R nm g else g) = { g with down := d, dkwp := k } := by
      split
      · unfold fdMark; split
        · split
          · exact ⟨g.down, g.dkwp, rfl⟩
          · exact ⟨_, _, rfl⟩
        · exact ⟨g.down, g.dkwp, rfl⟩
      · exact ⟨g.down, g.dkwp, rfl⟩
    obtain ⟨d, k, e⟩ := e
    have e2 : ∃ x, gyMark gx (if fd then fdMark R nm g else g) = { g with down := d, dkwp := k, ext := x } := by
      rw [e]; cases gx with
      | none => exact ⟨g.ext, rfl⟩
      | some p => obtain ⟨a, b, c⟩ := p; exact ⟨_, rfl⟩
    obtain ⟨x, e2⟩ := e2
    rw [e2]; cases alt
    · exact ⟨d, k, g.altp, _, _, x, rfl⟩
    · exact ⟨d, k, _, _, _, x, rfl⟩
  obtain ⟨d, k, q, t, u, x, h⟩ := hin
  refine ⟨d, k, q, t, u, fun s => x s ++ ((R.castExt nm alt g.fresh).filter (·.1 == s)).map (·.2), ?_⟩
  show cxMark _ _ = _
  rw [h]; rfl

theorem castMark_ok (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (c : CS) (sp : Nat) (ad : List Nat) (gx : Option (Nat × Nat × Bool)) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (castMark R fd alt nm c.ps.s.g sp ad gx) c) ∧ Valid₆ (setGame (castMark R fd alt nm c.ps.s.g sp ad gx) c).ps.s := by
  have e := castMark_objs R fd alt nm c.ps.s.g sp ad gx
  refine ⟨setGame_inv _ c h (congrArg (List.map _) e.1) e.2 (congrArg (List.map _) e.1), v6_of_back c.ps.s _ (keeps_of_map _ _ (congrArg (List.map _) e.1).symm) (fun x hx _ => hx) h6⟩

/-- item 3 (R32): the generic cast cost part, paid as the cast goes through -/
def xcMark (R : Rules) (nm : Nat) (g : Game) : Game := { g with objs := g.objs.map (R.xcast.h g nm) }

theorem xcMark_idz (R : Rules) (nm : Nat) (g : Game) :
    (xcMark R nm g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [xcMark, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (R.xcast.hh g nm o).1, (R.xcast.hh g nm o).2.1]

theorem xcMark_zt (R : Rules) (nm : Nat) (g : Game) : (xcMark R nm g).objs.map zt = g.objs.map zt := by
  simp only [xcMark, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, zt, (R.xcast.hh g nm o).2.1, (R.xcast.hh g nm o).2.2.1]

theorem xcMark_ok (R : Rules) (nm : Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (xcMark R nm c.ps.s.g) c) ∧ Valid₆ (setGame (xcMark R nm c.ps.s.g) c).ps.s :=
  ⟨setGame_inv _ c h (xcMark_idz R nm _) rfl (xcMark_zt R nm _),
   v6_of_back c.ps.s _ (keeps_of_map _ _ (xcMark_idz R nm _).symm) (fun x hx _ => hx) h6⟩

/-! ## 702.132a assist (R35, GAPS 340) -/

/-- the helper the caster pl chose for the spell about to get id g.fresh and the generic amount the helper
pays: the first row [spell id, caster, helper, amount] of Game.ext 12 for that spell (written by the
caster's choice, a special-action input of a leaf module, CR/KwAssistLoop); only for a card with assist
and a helper other than the caster -/
def asOf (R : Rules) (g : Game) (pl nm : Nat) : Option (Nat × Nat) :=
  if R.assist nm then
    match (g.ext 12).find? (fun r => r.take 2 == [Int.ofNat g.fresh, Int.ofNat pl]) with
    | some [_, _, h, a] => if h.toNat ≠ pl then some (h.toNat, a.toNat) else none
    | _ => none
  else none

/-- the generic mana the helper pays (0 without a helper) -/
def asAmt (R : Rules) (g : Game) (pl nm : Nat) : Nat := ((asOf R g pl nm).map (·.2)).getD 0

/-- the generic cost the helper pays -/
def asCost (n : Nat) : Cost := { zeroCost with generic := n }

/-- the pools after the helper paid (unchanged without a helper or if the helper can't pay) -/
def asPools (c : CS) : Option (Nat × Nat) → List Mana
  | none => c.pools
  | some (h, n) => match payS c h (asCost n) with
    | some p => c.pools.set h p
    | none => c.pools

/-- 702.132a: before the caster pays, the helper pays up to the generic part of the total cost -/
def asGo (c : CS) (a : Option (Nat × Nat)) : CS := { c with pools := asPools c a }

/-- the helper's part is possible: no more than the generic mana of the total cost, and paid in full -/
def asOK (c : CS) (total : Cost) : Option (Nat × Nat) → Bool
  | none => true
  | some (h, n) => decide (n ≤ total.generic) && (payS c h (asCost n)).isSome

def hybridCastChoiceTag : Nat := 161

/-- Choices are recorded by caster and pre-cast card identity. The
values are zero for a symbol's first half and one for its second. -/
def hybridCastSelection (g : Game) (player card : Nat) : List Int :=
  let selected := (g.ext hybridCastChoiceTag).find? (fun row => row.take 2 == [(player : Int), (card : Int)])
  (selected.map (·.drop 2)).getD []

def activeHybridSymbols (R : Rules) (g : Game) (player card name : Nat)
    (faceDown : Bool) (alt : Option Nat) : List (Cost × Cost) :=
  if faceDown || frL g player card then [] else R.hybridSymbols name alt

def hybridCastChoicesOK (R : Rules) (g : Game) (player card name : Nat)
    (faceDown : Bool) (alt : Option Nat) : Bool :=
  let symbols := activeHybridSymbols R g player card name faceDown alt
  let selected := hybridCastSelection g player card
  symbols.isEmpty || (symbols.length == selected.length && selected.all (fun half => half == 0 || half == 1))

def applyHybridChoices (base : Cost) (symbols : List (Cost × Cost)) (choices : List Int) : Cost :=
  (symbols.zip choices).foldl (fun total (symbol, choice) =>
    let half := if choice == 0 then symbol.1 else symbol.2
    costPlus total half) base

private def resolutionManaFields (mana : Mana) : List Int :=
  [mana.w, mana.u, mana.b, mana.r, mana.g, mana.c].map Int.ofNat

private def resolutionCastCostRow (player card : Nat) (cost : Cost) (variableSymbols : Nat) : List Int :=
  [Int.ofNat player, Int.ofNat card, Int.ofNat cost.generic, Int.ofNat cost.snowS] ++
    resolutionManaFields cost.colored ++ resolutionManaFields cost.phy ++ [Int.ofNat variableSymbols]

private def readResolutionCastTerms (player card : Nat) : List Int → Option (Cost × Nat)
  | p :: i :: generic :: snow :: w :: u :: b :: r :: g :: c :: pw :: pu :: pb :: pr :: pg :: pc :: rest =>
    if rest.length ≤ 1 && p == Int.ofNat player && i == Int.ofNat card then
      some ({
        generic := generic.toNat
        snowS := snow.toNat
        colored := ⟨w.toNat, u.toNat, b.toNat, r.toNat, g.toNat, c.toNat⟩
        phy := ⟨pw.toNat, pu.toNat, pb.toNat, pr.toNat, pg.toNat, pc.toNat⟩ },
        (rest.head?.getD 0).toNat)
    else none
  | _ => none

private theorem readResolutionCastTerms_roundtrip (player card : Nat) (cost : Cost) (symbols : Nat) :
    readResolutionCastTerms player card (resolutionCastCostRow player card cost symbols) = some (cost, symbols) := by
  obtain ⟨⟨⟩, _, _, ⟨⟩⟩ := cost
  simp [readResolutionCastTerms, resolutionCastCostRow, resolutionManaFields]

private def issuePricedResolutionCast (player card : Nat) (cost : Cost) (fallback : Option Zone)
    (eligible : Game → Bool) (variableSymbols : Nat) : EffI :=
  .book (fun g =>
    if liveP g player && eligible g && !freeFor g player card then
      { g with
        fcast := g.fcast ++ [(player, card, fallback)]
        ext := fun tag => if tag = resolutionCastCostTag then
          g.ext tag ++ [resolutionCastCostRow player card cost variableSymbols] else g.ext tag }
    else g) (fun g => by
      dsimp only
      split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- A resolving effect can offer an exiled card at a specified cost.
The cost is scoped to the same immediate-cast permission as the timing exception. -/
def offerResolutionCast (player card : Nat) (cost : Cost) (fallback : Option Zone)
    (variableSymbols : Nat := 0) : EffI :=
  issuePricedResolutionCast player card cost fallback (fun g =>
    (objById g card).any (fun o => o.zone == .exile && !o.p.nontrad)) variableSymbols

/-- A resolving ability can offer a specific card in that player's own
hand at its configured alternative cost. Declining leaves it in hand. -/
def offerHandResolutionCast (player card : Nat) (cost : Cost) (variableSymbols : Nat := 0) : EffI :=
  issuePricedResolutionCast player card cost none (fun g =>
    (findHand g player card).any (fun o => !o.p.nontrad)) variableSymbols

private def resolutionCastTermsOf (g : Game) (player card : Nat) : Option (Cost × Nat) :=
  if freeFor g player card then
    (g.ext resolutionCastCostTag).reverse.findSome? (readResolutionCastTerms player card)
  else none

def resolutionCastCostOf (g : Game) (player card : Nat) : Option Cost :=
  (resolutionCastTermsOf g player card).map Prod.fst

def resolutionCastVariableSymbols (g : Game) (player card : Nat) : Nat :=
  ((resolutionCastTermsOf g player card).map Prod.snd).getD 0

theorem resolutionCastCostOf_offer (g : Game) (player card : Nat) (cost : Cost)
    (fallback : Option Zone) (live : liveP g player = true)
    (eligible : (objById g card).any (fun o => o.zone == .exile && !o.p.nontrad) = true)
    (available : freeFor g player card = false) (variableSymbols : Nat := 0) :
    let offered := (offerResolutionCast player card cost fallback variableSymbols).run g
    resolutionCastCostOf offered player card = some cost ∧
      resolutionCastVariableSymbols offered player card = variableSymbols := by
  simp only [offerResolutionCast, issuePricedResolutionCast, EffI.run, live, eligible, available, Bool.not_false,
    Bool.and_self, ite_true]
  simp [resolutionCastCostOf, resolutionCastVariableSymbols, resolutionCastTermsOf,
    freeFor, List.any_append, readResolutionCastTerms_roundtrip]

theorem resolutionCastCostOf_handOffer (g : Game) (player card : Nat) (cost : Cost)
    (live : liveP g player = true)
    (eligible : (findHand g player card).any (fun o => !o.p.nontrad) = true)
    (available : freeFor g player card = false) (variableSymbols : Nat := 0) :
    let offered := (offerHandResolutionCast player card cost variableSymbols).run g
    resolutionCastCostOf offered player card = some cost ∧
      resolutionCastVariableSymbols offered player card = variableSymbols := by
  simp only [offerHandResolutionCast, issuePricedResolutionCast, EffI.run, live, eligible, available,
    Bool.not_false, Bool.and_self, ite_true]
  simp [resolutionCastCostOf, resolutionCastVariableSymbols, resolutionCastTermsOf,
    freeFor, List.any_append, readResolutionCastTerms_roundtrip]

theorem handResolutionCast_missing (g : Game) (player card : Nat) (cost : Cost)
    (missing : findHand g player card = none) (variableSymbols : Nat := 0) :
    (offerHandResolutionCast player card cost variableSymbols).run g = g := by
  simp [offerHandResolutionCast, issuePricedResolutionCast, EffI.run, missing]

@[simp] theorem resolutionCastCostOf_closed (g : Game) (player card : Nat) :
    resolutionCastCostOf (dropG g) player card = none := by
  simp [resolutionCastCostOf, resolutionCastTermsOf, dropG, freeFor]

def resolutionCastChoiceOK (g : Game) (player card x : Nat) (alternative : Option Nat) : Bool :=
  freeChoiceOK (frL g player card) (if resolutionCastVariableSymbols g player card == 0 then x else 0) alternative

/-- A permission that names a cost supplies the X symbols in that cost. -/
def resolutionCastRules (R : Rules) (g : Game) (player card name : Nat) : Rules :=
  let symbols := (resolutionCastTermsOf g player card).map Prod.snd
  { R with xs := fun queried => if queried == name then symbols.getD (R.xs queried) else R.xs queried }

/-- The announced cost before splitting its Phyrexian symbols into mana and life. -/
def castAnnouncedCost (R : Rules) (g : Game) (pl i nm : Nat) (fd : Bool)
    (alt : Option Nat) (adds : List Nat) : Nat → Cost :=
  let free := freePriceFor g pl i
  let base := costLast R g pl i nm free adds (costCastF R fd free nm alt adds)
  let base := match resolutionCastCostOf g pl i with
    | some price => fun name => if name == nm then
        adds.foldl (fun cost key => costPlus cost ((R.adds nm).getD key zeroCost)) price
      else base name
    | none => base
  let symbols := activeHybridSymbols R g pl i nm fd alt
  fun name => if name == nm then applyHybridChoices (base name) symbols (hybridCastSelection g pl i) else base name

/-- 107.4f, 119.4 and 614.17b: the selected Phyrexian life payment
requires sufficient life and an event that can be chosen as a cost. -/
def phyPaymentOK (g : Game) (pl n : Nat) : Bool :=
  phyOK g pl n && !ReplGame.costProhibited g (.prim pl (.life pl (-(2 * n : Int))))

/-- Add a cast receipt for the helper's share of an Assist payment. -/
def assistCastRules (R : Rules) (before : CS) : Option (Nat × Nat) → Rules
  | none => R
  | some (helper, amount) =>
    let after := asGo before (some (helper, amount))
    let colors := manaColorsPaid (before.pools.getD helper {}) (after.pools.getD helper {})
    { R with castExt := fun name alternative spell =>
        R.castExt name alternative spell ++ [(assistColorsTag, Int.ofNat spell :: colors)] }

/-- the castC input state: marked face down, with the alternative cost paid, (R35) the graveyard
permission used and the assist helper's payment made, only when the cast goes through (ok) -/
def fdIn (R : Rules) (fd ok : Bool) (nm : Nat) (c : CS) (alt : Option Nat := none) (sp : Nat := 0) (ad : List Nat := []) (gx : Option (Nat × Nat × Bool) := none) (asp : Option (Nat × Nat) := none) (ph : Nat × Nat := (0, 0)) : CS :=
  if ok then
    let rules := assistCastRules R c asp
    setGame (phyG ph.1 ph.2 (xcMark rules nm (castMark rules fd alt nm c.ps.s.g sp ad gx))) (asGo c asp)
  else c
/-- 107.4f (R44): paying Phyrexian life keeps every invariant (objects and the id counter untouched) -/
theorem phyG_ok (pl n : Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (phyG pl n c.ps.s.g) c) ∧ Valid₆ (setGame (phyG pl n c.ps.s.g) c).ps.s := by
  have e := phyG_objs pl n c.ps.s.g
  exact ⟨setGame_inv _ c h (congrArg (List.map _) e.1) e.2 (congrArg (List.map _) e.1), v6_of_back c.ps.s _ (keeps_of_map _ _ (congrArg (List.map _) e.1).symm) (fun x hx _ => hx) h6⟩

theorem fdIn_objs (R : Rules) (fd ok : Bool) (nm : Nat) (c : CS) (alt : Option Nat := none) (sp : Nat := 0) (ad : List Nat := []) (gx : Option (Nat × Nat × Bool) := none) (asp : Option (Nat × Nat) := none) (ph : Nat × Nat := (0, 0)) :
    ∃ f : GO → GO, (fdIn R fd ok nm c alt sp ad gx asp ph).ps.s.g.objs = c.ps.s.g.objs.map f ∧ Kept f ∧
      (fdIn R fd ok nm c alt sp ad gx asp ph).ps.s.g.fresh = c.ps.s.g.fresh := by
  unfold fdIn; split
  · let rules := assistCastRules R c asp
    have e := castMark_objs rules fd alt nm c.ps.s.g sp ad gx
    have p := phyG_objs ph.1 ph.2 (xcMark rules nm (castMark rules fd alt nm c.ps.s.g sp ad gx))
    refine ⟨rules.xcast.h (castMark rules fd alt nm c.ps.s.g sp ad gx) nm, ?_,
      rules.xcast.hh _ nm, p.2.trans e.2⟩
    show (phyG ph.1 ph.2 (xcMark rules nm (castMark rules fd alt nm c.ps.s.g sp ad gx))).objs = _
    rw [p.1]
    show (castMark rules fd alt nm c.ps.s.g sp ad gx).objs.map _ = _
    rw [e.1]
  · exact ⟨fun o => o, by simp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem fdIn_ok (R : Rules) (fd ok : Bool) (nm : Nat) (c : CS) (alt : Option Nat) (sp : Nat) (ad : List Nat) (gx : Option (Nat × Nat × Bool)) (asp : Option (Nat × Nat)) (ph : Nat × Nat) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (fdIn R fd ok nm c alt sp ad gx asp ph) ∧ Valid₆ (fdIn R fd ok nm c alt sp ad gx asp ph).ps.s := by
  unfold fdIn; split
  · let rules := assistCastRules R c asp
    have l := castMark_ok rules fd alt nm (asGo c asp) sp ad gx h h6
    have l2 := xcMark_ok rules nm (setGame (castMark rules fd alt nm c.ps.s.g sp ad gx) (asGo c asp)) l.1 l.2
    exact phyG_ok ph.1 ph.2 _ l2.1 l2.2
  · exact ⟨h, h6⟩
/-- 601.2b: a spell cast with recorded choices resolves with the effect of its mode and X -/
def effChosen (R : Rules) (chs : List (Nat × (Nat × Nat × List Tgt))) (kicks : List (Nat × List Nat)) (k : Nat × Nat)
    (dvs : List (Nat × List Nat) := []) (original : Option Nat := none) : EffI :=
  let choiceId := original.getD k.1
  if k.2 = 0 then match chs.lookup choiceId with
    | some c => match dvs.lookup choiceId with
      | some d => if d.isEmpty then R.effMX k c.1 c.2.1 ((kicks.lookup choiceId).getD [])
                  else R.effDv k c.1 c.2.1 ((kicks.lookup choiceId).getD []) d
      | none => R.effMX k c.1 c.2.1 ((kicks.lookup choiceId).getD [])
    | none => R.eff k
  else R.eff k

/-- W2 (115.7, 115.7a-f): a target change made by an effect, ext 52 row [spell id, position, kind (0 player,
1 object), id]: the latest row for (spell, position) replaces the target chosen at that position; every
other target, the mode, X and the division stay as chosen (115.7f, 115.8, 700.2f) -/
def retgtAt (rows : List (List Int)) (id j : Nat) (t : Tgt) : Tgt :=
  match (rows.filter (fun r => r.take 2 == [Int.ofNat id, Int.ofNat j])).getLast? with
  | some [_, _, k, n] => if k == 0 then .pl n.toNat else if k == 1 then .obj n.toNat else t
  | _ => t

def retgtL (rows : List (List Int)) (id : Nat) : Nat → List Tgt → List Tgt
  | _, [] => []
  | j, t :: ts => retgtAt rows id j t :: retgtL rows id (j + 1) ts

/-- 601.2c: its targets are the ones chosen when it was cast (W2: as changed since by 115.7 effects) -/
def tgtC (s : FC) (tgt : (Nat × Nat) → List Tgt) (k : Nat × Nat) : List Tgt :=
  if k.2 = 0 then match s.chs.lookup k.1 with
    | some c => retgtL (s.cc.c.ps.s.g.ext 52) k.1 0 c.2.2
    | none =>
      match s.cc.c.ps.s.spellCopies.lookup k.1 with
      | some origin =>
        match origin.newTargets.orElse (fun _ => (s.chs.lookup origin.original).map (·.2.2)) with
        | some targets => retgtL (origin.targetChanges ++ s.cc.c.ps.s.g.ext 52) k.1 0 targets
        | none => tgt k
      | none => tgt k
  else tgt k

/-- 502.2 with reword 58: the day/night check as a new turn begins. `pl` was the previous
turn's active player and cast `n` spells in it. If it is neither day nor night, nothing; if
that player has left the game, skip (reword 58); otherwise literal 502.2. On the first turn
there is no previous turn and the check never runs (the loop only calls it when a turn ends). -/
def dnTurn (g : Game) (pl n : Nat) (dn : Option CR.DayNightPrev.DN) : Option CR.DayNightPrev.DN :=
  if (g.pls[pl]?).any (fun x => !x.lost) then dn.map (fun d => CR.DayNightPrev.check d [⟨pl, n⟩]) else dn

/-- Cast receipts since the start of the previous team's turn, in order.
Copies placed directly on the stack have no cast receipt. -/
def teamTurnCasters (g : Game) (active : Nat) : List Nat :=
  (g.evs.drop (NthResolutionTrigger.firstTurnEvent g)).filterMap fun
    | .cast _ _ caster => if teamOf g caster == teamOf g active then some caster else none
    | _ => none

/-- 502.2a: day needs one caster anywhere on the previous active team.
Night needs two spells cast by the same member of that team. -/
def dayNightCheck (g : Game) (active casts : Nat) (dn : Option CR.DayNightPrev.DN) :
    Option CR.DayNightPrev.DN :=
  if teamTurns g then
    let casters := teamTurnCasters g active
    dn.map fun
      | .day => if casters.isEmpty then .night else .day
      | .night => if casters.any (fun player => decide (2 ≤ casters.count player)) then .day else .night
  else dnTurn g active casts dn

/-- An added untap step within the same turn uses the existing designation. -/
def dayNightForStep (R : Rules) (s : FC) : Option CR.DayNightPrev.DN :=
  if (pnext R false (fsOf s)).turn = s.pos.turn then s.dn
  else dayNightCheck s.cc.c.ps.s.g s.pos.active s.casts s.dn

/-- 103.8a: in a two-player game the starting player skips the draw of their first turn (the
draw step's draw is replaced by nothing on turn 1) -/
def skipX (R : Rules) (s : FC) (X : RCtx) : RCtx :=
  -- R34 (GAPS 341): the day/night as the next step begins (the value fcstep stores in FC.dn when it is the untap step)
  let X1 : RCtx := { X with dnNow := dayNightForStep R s, drawR := ReplGame.drawWith X.drawR }   -- core item 2: the draw step's draw through the game's replacement rows (combat damage reads them itself: ReplDmg.primGR in damageStepR)
  if s.turnNo = 1 ∧ R.table.n = 2 then { X1 with drawR := fun _ _ => some (.prims 0 []) } else X1

/-- A registered fused profile identifies both printed halves and the
effect-table mode for each half. The stack keeps one spell identity. -/
def fusedResolutionTag : Nat := 216

/-- A five-column row is the default for the profile. A six-column row
selects the two half modes for one announced combined mode. -/
def fusedModeRows (g : Game) (o : GO) : List (Option Nat × (Nat × Nat)) :=
  if o.lay == Lay.fuse && o.nrm.isSome && !o.altUp then
    match o.alt with
    | [left, right] =>
      (g.ext fusedResolutionTag).filterMap fun
        | combined :: first :: second :: modes =>
          if [combined, first, second] == [(o.p.name : Int), (left.name : Int), (right.name : Int)] then
            match modes with
            | [.ofNat leftMode, .ofNat rightMode] => some (none, leftMode, rightMode)
            | [.ofNat mode, .ofNat leftMode, .ofNat rightMode] => some (some mode, leftMode, rightMode)
            | _ => none
          else none
        | _ => none
    | _ => []
  else []

def fusedModeChoice (rows : List (Option Nat × (Nat × Nat))) (mode : Nat) : Option (Nat × Nat) :=
  (rows.lookup (some mode)).orElse (fun _ => rows.lookup none)

def fusedResolutionModes (g : Game) (entry : Nat × Nat) (mode : Nat) : Option (Nat × Nat) := do
  if !isSpell entry || spellUsesFaceDownProfile g entry.1 then none else
    let spell ← objById g entry.1
    if spell.zone == .stack then fusedModeChoice (fusedModeRows g spell) mode else none

def announcedSpellMode (s : FC) (identity : Nat) : Nat :=
  ((s.chs.lookup identity).map (·.1)).getD 0

private def fusedTargetPartsOK (R : Rules) (left leftMode right rightMode : Nat)
    (targets : List Tgt) (boundary : Nat) : Bool :=
  targetCountOK R left leftMode boundary &&
    targetCountOK R right rightMode (targets.length - boundary) &&
    tgroupsOK (R.tinst left leftMode) (targets.take boundary) &&
    tgroupsOK (R.tinst right rightMode) (targets.drop boundary)

/-- Search the announcement in left-to-right order for a boundary between the
two halves' targets. Each half checks its own target count and target groups. -/
def fusedTargetSplit (R : Rules) (left leftMode right rightMode : Nat)
    (targets : List Tgt) : Option Nat :=
  (List.range (targets.length + 1)).find? (fusedTargetPartsOK R left leftMode right rightMode targets)

def fusedTargetChoiceTag : Nat := 218

/-- A supplied boundary names the announced spell identity, combined
profile and mode. Copies read the original announcement. -/
def chosenFusedTargetSplit (g : Game) (spell combined mode : Nat)
    (R : Rules) (left leftMode right rightMode : Nat) (targets : List Tgt) : Option Nat :=
  match (g.ext fusedTargetChoiceTag).find? (fun row => row.take 3 ==
    [(spell : Int), (combined : Int), (mode : Int)]) with
  | none => fusedTargetSplit R left leftMode right rightMode targets
  | some [_, _, _, .ofNat boundary] =>
    if boundary ≤ targets.length ∧ fusedTargetPartsOK R left leftMode right rightMode targets boundary = true
    then some boundary else none
  | _ => none

theorem fusedTargetSplit_valid (R : Rules) (left leftMode right rightMode : Nat)
    (targets : List Tgt) (split : Nat)
    (found : fusedTargetSplit R left leftMode right rightMode targets = some split) :
    targetCountOK R left leftMode split = true ∧
    targetCountOK R right rightMode (targets.length - split) = true ∧
    tgroupsOK (R.tinst left leftMode) (targets.take split) = true ∧
    tgroupsOK (R.tinst right rightMode) (targets.drop split) = true := by
  have checked := List.find?_some found
  simpa only [fusedTargetPartsOK, Bool.and_eq_true, and_assoc] using checked

private def declaresTargets (R : Rules) (name mode : Nat) : Bool :=
  R.ntg name mode != 0 || (R.minTg name mode).isSome || !(R.tinst name mode).isEmpty

/-- Older card data can specify the target choices solely on the combined spell.
When half-specific target data is present, those choices must also be valid. -/
def fusedTargetsOK (R : Rules) (g : Game) (o : GO) (faceDown : Bool)
    (player mode : Nat) (targets : List Tgt) : Bool :=
  if faceDown || o.lay != Lay.fuse || o.nrm.isNone || o.altUp then true
  else if o.zone != .hand || o.owner != player then false
  else
    let rows := fusedModeRows g o
    match fusedModeChoice rows mode, o.alt with
    | some (leftMode, rightMode), [left, right] =>
      !(declaresTargets R left.name leftMode || declaresTargets R right.name rightMode) ||
        (chosenFusedTargetSplit g g.fresh o.p.name mode R left.name leftMode right.name rightMode targets).isSome
    | _, _ => rows.isEmpty

/-- A combined face-up Fuse proposal must come from the caster's own hand. -/
theorem fusedTargetsOK_own_hand (R : Rules) (g : Game) (o : GO) (player mode : Nat)
    (targets : List Tgt) (layout : o.lay = Lay.fuse) (normal : o.nrm.isSome = true)
    (combined : o.altUp = false) (accepted : fusedTargetsOK R g o false player mode targets = true) :
    o.zone = .hand ∧ o.owner = player := by
  have present : o.nrm.isNone = false := by cases found : o.nrm <;> simp_all
  by_cases hand : o.zone = .hand
  · by_cases own : o.owner = player
    · exact ⟨hand, own⟩
    · simp [fusedTargetsOK, layout, present, combined, hand, own] at accepted
  · simp [fusedTargetsOK, layout, present, combined, hand] at accepted

private def fusedHalfChoices (chs : List (Nat × (Nat × Nat × List Tgt))) (id mode : Nat) :
    List (Nat × (Nat × Nat × List Tgt)) :=
  let announced := (chs.lookup id).getD (0, 0, [])
  (id, mode, announced.2) :: chs

def fusedTargetTag : Nat := 217

private def fusedTargetFromRow (spell : Nat) : List Int → Option Tgt
  | [owner, 0, .ofNat player] => if owner == (spell : Int) then some (.pl player) else none
  | [owner, 1, .ofNat target] => if owner == (spell : Int) then some (.obj target) else none
  | _ => none

/-- The current half's targets are in announcement order after retargeting.
An empty slice is recorded separately from the absence of a configured slice. -/
def fusedTargetsInEffect (g : Game) (spell : Nat) : Option (List Tgt) :=
  let rows := g.ext fusedTargetTag
  if rows.contains [(spell : Int)] then some (rows.filterMap (fusedTargetFromRow spell)) else none

private def fusedTargetRow (spell : Nat) : Tgt → List Int
  | .pl player => [Int.ofNat spell, 0, Int.ofNat player]
  | .obj target => [Int.ofNat spell, 1, Int.ofNat target]

private def fusedTargetRows (spell : Nat) (targets : List Tgt) : List (List Int) :=
  [(spell : Int)] :: targets.map (fusedTargetRow spell)

def fusedTargetBook (spell : Nat) (rows : List (List Int)) : EffI :=
  .book (fun g =>
    { g with
      ext := fun tag =>
        if tag == fusedTargetTag then rows ++ (g.ext tag).filter (fun row => row.head? != some (spell : Int))
        else g.ext tag }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private theorem fusedTargetFromRow_other (spell : Nat) (row : List Int)
    (other : row.head? ≠ some (spell : Int)) : fusedTargetFromRow spell row = none := by
  unfold fusedTargetFromRow
  split <;> simp_all

/-- The effect receives exactly the selected half's list, preserving position and kind. -/
theorem fusedTargetsInEffect_selected (g : Game) (spell : Nat) (targets : List Tgt) :
    fusedTargetsInEffect ((fusedTargetBook spell (fusedTargetRows spell targets)).run g) spell =
      some targets := by
  have remaining : ((g.ext fusedTargetTag).filter (fun row => row.head? != some (spell : Int))).filterMap
      (fusedTargetFromRow spell) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro row member
    have different := (List.mem_filter.mp member).2
    simp only [bne_iff_ne] at different
    exact fusedTargetFromRow_other spell row different
  have decode (target : Tgt) : fusedTargetFromRow spell (fusedTargetRow spell target) = some target := by
    cases target with
    | obj id =>
      change (if Int.ofNat spell == Int.ofNat spell then some (Tgt.obj id) else none) = _
      simp
    | pl player =>
      change (if Int.ofNat spell == Int.ofNat spell then some (Tgt.pl player) else none) = _
      simp
  have decoded : (targets.map (fusedTargetRow spell)).filterMap (fusedTargetFromRow spell) = targets := by
    simp [List.filterMap_map, Function.comp_def, decode]
  simp [fusedTargetsInEffect, fusedTargetBook, EffI.run, fusedTargetRows,
    List.filterMap_cons, List.filterMap_append, fusedTargetFromRow, decoded, remaining]

def fusedTargetSlices (s : FC) (R : Rules) (entry : Nat × Nat)
    (announcement leftMode rightMode : Nat) : Option (List Tgt × List Tgt) := do
  let spell ← objById s.cc.c.ps.s.g entry.1
  match spell.alt with
  | [left, right] =>
    if declaresTargets R left.name leftMode || declaresTargets R right.name rightMode then do
      let recorded ← s.chs.lookup announcement
      let boundary ← chosenFusedTargetSplit s.cc.c.ps.s.g announcement spell.p.name recorded.1
        R left.name leftMode right.name rightMode recorded.2.2
      let targets := tgtC s (fun _ => []) entry
      some (targets.take boundary, targets.drop boundary)
    else none
  | _ => none

def fusedHalfEffects (s : FC) (R : Rules) (entry : Nat × Nat) (original : Option Nat)
    (leftMode rightMode : Nat) : EffI × EffI :=
  let id := original.getD entry.1
  let half := fun mode => effChosen R (fusedHalfChoices s.chs id mode) s.kicks entry s.dvs original
  match fusedTargetSlices s R entry id leftMode rightMode with
  | none => (half leftMode, half rightMode)
  | some (leftTargets, rightTargets) =>
    let saved := (s.cc.c.ps.s.g.ext fusedTargetTag).filter (fun row => row.head? == some (entry.1 : Int))
    let withTargets (targets : List Tgt) (mode : Nat) : EffI :=
      .seq (fusedTargetBook entry.1 (fusedTargetRows entry.1 targets))
        (.seq (half mode) (fusedTargetBook entry.1 saved))
    (withTargets leftTargets leftMode, withTargets rightTargets rightMode)

/-- 702.102d: run the two announced effects in order on the same stack
entry. Copies reuse the announcement and read their own retargeted list. -/
def spellEffects (s : FC) (R : Rules) (entry : Nat × Nat) : EffI :=
  let original := (s.cc.c.ps.s.spellCopies.lookup entry.1).map (·.original)
  let id := original.getD entry.1
  match fusedResolutionModes s.cc.c.ps.s.g entry (announcedSpellMode s id) with
  | none => effChosen R s.chs s.kicks entry s.dvs original
  | some (left, right) =>
    let (first, second) := fusedHalfEffects s R entry original left right
    .seq first second

/-- Apply the left half completely before applying the right half. -/
theorem fused_resolution_order (s : FC) (R : Rules) (entry : Nat × Nat) (left right : Nat)
    (configured :
      let original := (s.cc.c.ps.s.spellCopies.lookup entry.1).map (·.original)
      fusedResolutionModes s.cc.c.ps.s.g entry
        (announcedSpellMode s (original.getD entry.1)) = some (left, right)) :
    let original := (s.cc.c.ps.s.spellCopies.lookup entry.1).map (·.original)
    let halves := fusedHalfEffects s R entry original left right
    (spellEffects s R entry).run s.cc.c.ps.s.g =
      halves.2.run (halves.1.run s.cc.c.ps.s.g) := by
  dsimp only at configured
  simp only [spellEffects, configured]
  cases fusedHalfEffects s R entry ((s.cc.c.ps.s.spellCopies.lookup entry.1).map (·.original)) left right
  rfl

/-- 702.85a: a cascade trigger (isCasc key) resolves as the engine's cascade; every other entry
by the card data (with the loop context) -/
def effLoop0 (s : FC) (R : Rules) (k : Nat × Nat) : EffI :=
  if isCasc k = true then Dig.cascLoop R s.cc.c.ps.s.g s.chs k.1
  else R.effCtx s.pos.active R.table.n k (spellEffects s R k)

/-- The controller of the resolving spell or the recorded controller
of the particular ability entry supplies its influence. -/
def effectRangeController (s : FC) (key : Nat × Nat) : Option Nat :=
  let waiting := s.cc.c.ps.s
  let g := waiting.g
  let source := objById g key.1
  if source.any (planarTriggerExempt g) then none
  else
    (if isSpell key then source.map (·.p.ctrl) else recordedAbilityController waiting key).filter
      fun controller => (combatRange g controller).isSome

/-- 614–616, 801.10 and 801.13a: the ordinary replacement step also
applies the resolving controller's range to the primitive instructions. -/
def replaceLoopEffect (s : FC) (key : Nat × Nat) (effect : EffI) : EffI :=
  match effectRangeController s key with
  | none => ReplGame.replT effect
  | some controller => ReplGame.rangedReplacement (fun g => protNow g s.cc.prot) controller effect

theorem replaceLoopEffect_without_range (s : FC) (key : Nat × Nat) (effect : EffI)
    (unlimited : effectRangeController s key = none) :
    replaceLoopEffect s key effect = ReplGame.replT effect := by
  simp [replaceLoopEffect, unlimited]

/-- 901.13: a present command-zone planar source in a supported
multiplayer Planechase game observes events and resolves effects
without range-of-influence filtering. -/
theorem planar_source_range_exempt (s : FC) (entry : Nat × Nat) (source : GO) (radius : Nat)
    (found : objById s.cc.c.ps.s.g entry.1 = some source)
    (multiplayer : 2 < s.cc.c.ps.s.g.pls.length)
    (ordinary : isGrandMelee s.cc.c.ps.s.g = false)
    (limited : combatRange s.cc.c.ps.s.g (trigCtl source) = some radius)
    (planechase : (s.cc.c.ps.s.g.ext planeswalkingRowTag).isEmpty = false)
    (command : source.zone = .command)
    (planar : (source.p.hasType SB.CT.plane || source.p.hasType SB.CT.phenomenon) = true) :
    (∀ event, triggerEventInRange s.cc.c.ps.s.g source event = true) ∧
      (∀ effect, replaceLoopEffect s entry effect = ReplGame.replT effect) := by
  have exempt : planarTriggerExempt s.cc.c.ps.s.g source = true := by
    simp [planarTriggerExempt, multiplayer, ordinary, limited, planechase, command, planar]
  refine ⟨fun event => planar_trigger_events_unrestricted _ _ event exempt, fun effect => ?_⟩
  apply replaceLoopEffect_without_range
  simp [effectRangeController, found, exempt]

private def protectDefeatedSiege (s : WG) (start : Nat) (g : Game) (o : GO) : GO :=
  if onBf o && o.p.siege && o.p.defense == 0 &&
      (g.evs.drop start).any (fun event => (wnew s g (ktFires g event)).any fun waiting =>
        let key := waiting.ab
        key.1 == o.p.id && isKT key && !isGT key &&
          (g.kwT[ktJ key]?).any (fun row => row.flag == siegeDefeatFlag) &&
          waitingAccepted s g waiting) then
    { o with p := { o.p with chapterPending := true } }
  else o

/-- Retain a Siege through resolution's state-based actions if the effect
has just triggered its defeat ability. The ordinary trigger round still
collects and puts the ability on the stack from the original event log. -/
def protectSiegeDefeat (s : WG) (effect : EffI) : EffI :=
  .look (·.evs.length) fun start =>
    .seq effect (.gen (protectDefeatedSiege s start) id
      (by intro g o; unfold protectDefeatedSiege; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun g => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

def effLoop (s : FC) (R : Rules) (k : Nat × Nat) : EffI :=
  protectSiegeDefeat s.cc.c.ps.s (replaceLoopEffect s k (PlayerControl.routeChoices (effLoop0 s R k)))

#guard
  let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game := { objs := [], pls := [seat, seat], fresh := 1, picks := fun query => query.1 }
  let ps : PS := { s := { g := g }, active := 0, holder := 0, passes := 0 }
  let state : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{}, {}] } } }
  let choice := EffI.choose 0 1 false 0 2 (fun _ _ => true) fun option =>
    .prims 0 [.life 0 (Int.ofNat (option + 1))]
  let effect := EffI.seq (PlayerControl.withScopedControl 1 0 none choice) choice
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => effect,
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false,
      ab := fun _ => [], mab := fun _ => [], main := true }
  let result := (effLoop state rules (0, 0)).run g
  (result.pls[0]?).any (·.life == 23) && (result.pls[1]?).any (·.life == 20) &&
    result.ext PlayerControl.scopedTag == []

def rulesC (s : FC) (R : Rules) : Rules := { R with eff := effLoop s R }
/-- 601.2f (R27): cost reductions (k generic) apply last, to the total with X, never below zero -/
def redC (k nm : Nat) (cost : Nat → Cost) : Nat → Cost := fun n => if n = nm then totalCost (cost n) 0 k else cost n

def castR (s : FC) (R : Rules) (nm x : Nat) (k : Nat := 0) : Rules := { rulesC s R with cost := redC k nm (costX R nm x) }

/-- 708.4/702.37c (R28, GAPS 333): a spell cast face down has no name, so the name-keyed 601.2f
reductions of Rules.cred (e.g. affinity printed on the card) do not apply to it -/
def credFD (R : Rules) (fd : Bool) (g : Game) (pl nm : Nat) : Nat := if fd then 0 else R.cred g pl nm

theorem credFD_fd (R : Rules) (g : Game) (pl nm : Nat) : credFD R true g pl nm = 0 := rfl
theorem credFD_up (R : Rules) (g : Game) (pl nm : Nat) : credFD R false g pl nm = R.cred g pl nm := rfl

/-- R37 (GAPS 346 (c)): the reductions that depend on the alternative cost alt chosen for the cast (Rules.credA); none face down -/
def credAF (R : Rules) (fd : Bool) (g : Game) (pl nm : Nat) (alt : Option Nat) : Nat := if fd then 0 else R.credA g pl nm alt
/-- R83 (GAPS 361): the coloured 601.2f reduction (Rules.credC, a Cost) of card nm, none face down (708.4) -/
def credCF (R : Rules) (fd : Bool) (g : Game) (pl nm : Nat) : Cost := if fd then { colored := {}, generic := 0 } else R.credC g pl nm

/-! ## R100: cost keywords as ONE record per cost kind, read from the object's characteristics

A cost keyword on a card (Perm.kwp entry (flag, parameter), 702.1c) is one table entry `ckTable flag`:
its kind and how its cost (or reduction) follows from the parameter. The cast input (`castC`) reads the
object's keywords through `ckR`: optional additional costs (opt) are appended to `Rules.adds` of the
card (chosen in `adds`, each at most once, recorded with the spell in `kicks`, read by its linked
effect `effMX ... adds`), alternative costs (alt) to `Rules.alts` (chosen in `alt`, at most one),
generic reductions (red) to `Rules.cred` (601.2f). Card data comes first, keywords after it, in kwp
order. -/

inductive CKind where
  | opt | alt | red
  deriving DecidableEq

structure CostKw where
  kind : CKind
  cost : Nat → Cost := fun n => { colored := {}, generic := n }            -- opt/alt: the cost named by the parameter (702.1a: "[keyword] cost")
  red : Game → Nat → Nat → Nat := fun _ _ _ => 0                           -- red: the generic reduction for caster pl and parameter n

/-- keyword flag numbers of the cost keywords (Perm.kwp first component) -/
def ckKicker : Nat := 200
def ckBuyback : Nat := 201
def ckEntwine : Nat := 202
def ckSquad : Nat := 203
def ckOffspring : Nat := 204
def ckReplicate : Nat := 205
def ckDash : Nat := 210
def ckEvoke : Nat := 211
def ckBlitz : Nat := 212
def ckOverload : Nat := 213
def ckBestow : Nat := 214
def ckPrototype : Nat := 215
def ckEmerge : Nat := 216
def ckCleave : Nat := 217
def ckImpending : Nat := 218
def ckAwaken : Nat := 219
def ckUndaunted : Nat := 230
def ckAffinity : Nat := 231

/-- 702.125a undaunted: {1} less per opponent (a player other than pl still in the game, 102.3) -/
def oppsIn (g : Game) (pl : Nat) : Nat :=
  ((List.range g.pls.length).filter fun q => q != pl && (g.pls[q]?).any (fun p => !p.lost)).length

/-- 702.41a affinity for [quality n]: {1} less per such permanent pl controls -/
def affCount (g : Game) (pl n : Nat) : Nat :=
  (g.objs.filter fun o => o.zone == .battlefield && o.p.ctrl == pl && Qual.hits g n o.p).length

/-- THE table: one entry per cost keyword -/
def ckTable (f : Nat) : Option CostKw :=
  if f = ckKicker ∨ f = ckBuyback ∨ f = ckEntwine ∨ f = ckSquad ∨ f = ckOffspring ∨ f = ckReplicate then
    some { kind := .opt }
  else if f = ckDash ∨ f = ckEvoke ∨ f = ckBlitz ∨ f = ckOverload ∨ f = ckBestow ∨
      f = ckEmerge ∨ f = ckCleave ∨ f = ckImpending ∨ f = ckAwaken then
    some { kind := .alt }
  else if f = ckUndaunted then some { kind := .red, red := fun g pl _ => oppsIn g pl }
  else if f = ckAffinity then some { kind := .red, red := fun g pl n => affCount g pl n }
  else none

/-- the costs of kind k the object's keywords name, in kwp order -/
def ckCosts (o : GO) (k : CKind) : List Cost :=
  o.p.kwp.filterMap fun v => (ckTable v.1).bind fun r => if r.kind = k then some (r.cost v.2) else none

/-- Keep the printed keyword attached to each optional cost index.
Squad and replicate permit repeated payment of the same instance. -/
def ckRepeatableAdds (o : GO) : List Bool :=
  o.p.kwp.filterMap fun v => (ckTable v.1).bind fun entry =>
    if entry.kind = .opt then some (v.1 == ckSquad || v.1 == ckReplicate) else none

/-- the total generic reduction the object's reduction keywords give caster pl now -/
def ckRed (g : Game) (o : GO) (pl : Nat) : Nat :=
  (o.p.kwp.map fun v => match ckTable v.1 with
    | some r => if r.kind = .red then r.red g pl v.2 else 0
    | none => 0).sum

/-- The two mana costs are combined only for the fused announcement.
The ordinary casts of either half continue to use that half's cost. -/
def fusedCostParts (o : GO) : Option (Nat × Nat) :=
  if o.lay == Lay.fuse && o.zone == .hand && o.nrm.isSome && !o.altUp then
    match o.alt with
    | [left, right] => some (left.name, right.name)
    | _ => none
  else none

/-- the rules a cast of object o is made under: card data, then o's cost keywords -/
def ckR (R : Rules) (o : GO) : Rules :=
  let name := o.p.name
  let alternatives := R.alts name ++ ckCosts o .alt
  let price := modalMayhemPrice R o
  let mayhemIndex := alternatives.length
  let fused := fusedCostParts o
  { R with
    cost := fun n => if n == name then
      (fused.map fun (left, right) => costPlus (R.cost left) (R.cost right)).getD (R.cost n)
      else R.cost n
    xs := fun n => if n == name then
      (fused.map fun (left, right) => R.xs left + R.xs right).getD (R.xs n)
      else R.xs n
    adds := fun n => if n = name then R.adds n ++ ckCosts o .opt else R.adds n
    repeatAdd := fun n index =>
      R.repeatAdd n index ||
        (n == name && decide ((R.adds n).length ≤ index) &&
          (ckRepeatableAdds o)[index - (R.adds n).length]?.getD false)
    alts := fun n => if n = name then alternatives ++ (price.map Prod.snd).toList else R.alts n
    mayhem := fun n => if n == name && price.isSome then some (some mayhemIndex) else R.mayhem n
    altOK := fun g pl n j =>
      if n == name && j == mayhemIndex then
        (price.map fun p => R.altOK g pl (graveAbilityName o) p.1).getD (R.altOK g pl n j)
      else R.altOK g pl n j
    hybridSymbols := fun n alt =>
      if n == name && alt.isNone then
        (fused.map fun (left, right) => R.hybridSymbols left none ++ R.hybridSymbols right none).getD
          (R.hybridSymbols n alt)
      else if n == name && alt == some mayhemIndex then
        (price.map fun p => R.hybridSymbols (graveAbilityName o) (some p.1)).getD (R.hybridSymbols n alt)
      else R.hybridSymbols n alt
    cred := fun g pl n => if n = name then R.cred g pl n + ckRed g o pl else R.cred g pl n }

/-- R83: reduce card nm's cost by the Cost r (118.7, Cost.redBy); other cards unchanged -/
def redCC (r : Cost) (nm : Nat) (cost : Nat → Cost) : Nat → Cost := fun n => if n = nm then (cost n).redBy r else cost n

theorem redBy_empty (k : Cost) : k.redBy { colored := {}, generic := 0 } = k := by
  cases k with | mk c gen s p => cases c; simp [Cost.redBy, Mana.add, CostReduce.sub6, CostReduce.over6]

/-- R83: with no coloured reduction the cost is the old one -/
@[simp] theorem redCC_default (nm : Nat) (cost : Nat → Cost) : redCC { colored := {}, generic := 0 } nm cost = cost := by
  funext n; unfold redCC; split <;> simp [redBy_empty]

theorem credCF_fd (R : Rules) (g : Game) (pl nm : Nat) : credCF R true g pl nm = { colored := {}, generic := 0 } := rfl

/-- 601.2a: a spell is cast when a card or copy moves to the stack from another zone -/
def isCastEv : Event → Bool
  | .zone _ _ fr .stack => fr != .stack
  | _ => false

def castCount (g : Game) : Nat := (g.evs.filter isCastEv).length

/-- spells the active player `ap` cast with input `mv` (events it added) -/
def newCasts (ap : Nat) (mv : Move) (g g' : Game) : Nat :=
  match mv with
  | .cast pl _ => if pl = ap then castCount g' - castCount g else 0
  | _ => 0


/-- 603.3b, 805.7: rank abilities from sources the player or their shared-turn team controls. -/
def setOrd (g : Game) (pl : Nat) (rk : List ((Nat × Nat) × Nat)) (ch : List (Nat × Nat) := []) : Game :=
  { g with tord := (fun k => match rk.lookup k with
      | some r => if g.objs.any (fun o => o.p.id == k.1 && seatAllowed g pl o.p.ctrl) then r else g.tord k
      | none => g.tord k),
           picks := fun q => if q.1 = pl then ((ch.lookup q.2).getD (g.picks q)) else g.picks q }   -- 608.2d: pl's picks for choices (own only)

theorem ordC_ok (c : CS) (pl : Nat) (rk) (ch : List (Nat × Nat)) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (setOrd c.ps.s.g pl rk ch) c) ∧ Valid₆ (setGame (setOrd c.ps.s.g pl rk ch) c).ps.s :=
  ⟨setGame_inv _ c h rfl rfl rfl, v6_of_back c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h6⟩

theorem concedeC_ok (c : CS) (pl : Nat) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (concedeG c.ps.s.g pl) c) ∧ Valid₆ (setGame (concedeG c.ps.s.g pl) c).ps.s :=
  ⟨setGame_inv _ c h rfl rfl rfl, v6_of_back c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h6⟩

theorem upC_ok (c : CS) (i : Nat) (h : Inv c) (h6 : Valid₆ c.ps.s) (choice : Option Nat := none) :
    Inv (setGame (upG c.ps.s.g i choice) c) ∧ Valid₆ (setGame (upG c.ps.s.g i choice) c).ps.s :=
  ⟨setGame_inv_of_fresh_le _ c h (stampG_idz _ i) (Nat.le_trans (Nat.le_succ _) (upG_fresh_le _ i choice)) (stampG_zt _ i), v6_of_back c.ps.s _ (keeps_of_map _ _ (stampG_idz _ i).symm) (fun x hx _ => hx) h6⟩

theorem upReady_ok (R : Rules) (cc : CC) (pl i : Nat) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (upReady R cc pl i).c ∧ Valid₆ (upReady R cc pl i).c.ps.s := by
  obtain ⟨idz, clock, tokens⟩ := upBoard_shape R cc.c.ps.s.g i
  have base : Inv (setGame (upBoard R cc.c.ps.s.g i) (upPaid R cc.c pl i)) ∧
      Valid₆ (setGame (upBoard R cc.c.ps.s.g i) (upPaid R cc.c pl i)).ps.s :=
    ⟨setGame_inv_of_fresh_le _ _ h idz clock tokens,
     v6_of_back cc.c.ps.s _ (keeps_of_map _ _ idz.symm) (fun x hx _ => hx) h6⟩
  exact trigC_ok _ _ _ _ _ base.1 base.2

/-- 606.3 (R26, GAPS 322): a loyalty ability of permanent src was already activated this turn
(any of its loyalty abilities: once per turn per permanent) -/
def loyUsed (R : Rules) (s : FC) (o : GO) (src : Nat) : Bool :=
  s.acts.any fun e => e.1 == src && ((abNow R.ab s.cc.c.ps.s.g o.p)[e.2]?.any fun a => a.loy.isSome)

def epicCastBanTag : Nat := 147

def epicCastBanned (g : Game) (player : Nat) : Bool :=
  (g.ext epicCastBanTag).contains [(player : Int)]

def recordEpicCastBan (player : Nat) (g : Game) : Game :=
  if epicCastBanned g player then g
  else { g with ext := fun tag =>
    if tag = epicCastBanTag then [(player : Int)] :: g.ext tag else g.ext tag }

theorem recordEpicCastBan_book (player : Nat) : BookOnly (recordEpicCastBan player) := by
  intro g
  unfold recordEpicCastBan
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- Install the ongoing cast prohibition as part of the spell's resolution. -/
def epicCastBan (player : Nat) : EffI :=
  .book (recordEpicCastBan player) (recordEpicCastBan_book player)

theorem epicCastBan_recorded (player : Nat) (g : Game) :
    epicCastBanned ((epicCastBan player).run g) player = true := by
  unfold epicCastBan EffI.run recordEpicCastBan
  split
  · assumption
  · simp [epicCastBanned]

/-! ## W2 (cast pipeline): split second, the cost/mode coupling gate, type-derived timing -/

/-- 702.61a: keyword flag bit of split second (SB.Perm.kw; one bit, so several instances are one, 702.61c) -/
def ssFlag : Nat := 61

/-- 702.61a: a spell with split second is on the stack -/
def ssOn (g : Game) : Bool := g.objs.any fun o => o.zone == .stack && o.p.kw.testBit ssFlag

/-- 601.2b/601.2c/601.2f (W2): the cast input's last check: no split second on the stack (702.61a), and the
mode chosen fits the cost choices (Rules.mOK: 700.2h mode costs, entwine/escalate, the kicked / bargained /
gift / teamwork / awaken / overload variant of the text and its targets) -/
def castGate (R : Rules) (g : Game) (pos : TurnPos) (nm md : Nat) (alt : Option Nat) (adds : List Nat) (fr : Bool) : Bool :=
  !ssOn g && R.mOK nm md alt adds && R.castWhen nm pos g &&   -- W2b: the card's own timing window (506.8a-f)
    (!R.noMC nm || alt.isSome || fr)   -- W2c (118.6a): a card with no mana cost only for another cost (fr: a free or cost-naming permission, or face down)

/-- 307.1/304.1/702.8a (W2): sorcery timing from the card's types: not an instant (a kindred instant has the
instant type, 308.1) and no flash -/
def tySorc (R : Rules) (o : GO) : Bool := !(o.p.ctype.testBit SB.CT.instant) && !R.flashO o

/-- the timing rule of a castC input for object o with cost choices alt/adds: as though it had flash when
the choices give it (601.3c), else from its types (tyTime), else the card data base -/
def sorcW (R : Rules) (o : GO) (alt : Option Nat) (adds : List Nat) (base : Nat → Bool) : Nat → Bool :=
  fun n => !(R.flashIf n alt adds && n == o.p.name) && (if R.tyTime && n == o.p.name then tySorc R o else base n)

/-- A conditional permission supplies flash for the submitted proposal.
Restrictions on the lasting permission still apply through sorcL. -/
def sorcProposal (R : Rules) (g : Game) (player : Nat) (card : GO)
    (faceDown : Bool) (alt : Option Nat) (adds : List Nat) : Nat → Bool :=
  fun name => !(name == card.p.name && R.flashWhen g player card faceDown alt adds) &&
    sorcW R card alt adds R.sorc name

/-- 702.62c: test casting prohibitions for Suspend without paying any
hypothetical spell cost. The special action pays its own cost separately. -/
def suspendCanBegin (R : Rules) (s : FC) (player : Nat) (o : GO) : Bool :=
  let c := s.cc.c
  !ssOn c.ps.s.g && !epicCastBanned c.ps.s.g player && R.castWhen o.p.name s.pos c.ps.s.g &&
    !R.suspendProhibited c.ps.s.g player o &&
    !R.isLand o.p.name && !o.p.ctype.testBit SB.CT.land &&
    !legCastBad c player o.p.id

/-- 116.2f/116.2h/116.2k (W2): when player pl may take the exiling special action k of hand card oa.1 now
(besides holding priority): by its timing kind Rules.exSAk -/
def saTime (R : Rules) (s : FC) (pl : Nat) (oa : GO × (Cost × Cost × Bool)) (k : Nat) : Bool :=
  match R.exSAk oa.1.p.name k with
  | 1 => seatAllowed s.cc.c.ps.s.g s.pos.active pl &&
      decide (s.pos.step = .main1 ∨ s.pos.step = .main2) && s.cc.c.ps.s.stack.isEmpty   -- 702.170a plot
  | 2 => suspendCanBegin R s pl oa.1 && mayCast (if R.tyTime then tySorc R oa.1 else R.sorc oa.1.p.name)       -- 116.2f suspend: whenever pl could begin to cast it
          (decide (s.pos.step = .main1 ∨ s.pos.step = .main2)) (seatAllowed s.cc.c.ps.s.g s.pos.active pl) s.cc.c.ps.s.stack.isEmpty
  | 3 => seatAllowed s.cc.c.ps.s.g s.pos.active pl                                                    -- 116.2h foretell: during pl's turn
  | _ => seatAllowed s.cc.c.ps.s.g s.pos.active pl && (!oa.2.2.2 || (decide (s.pos.step = .main1 ∨ s.pos.step = .main2) && s.cc.c.ps.s.stack.isEmpty))

/-- 702.62a: the new exile object receives the configured Suspend
count, looking up the keyword on that object's printed characteristics. -/
def suspendEntryCount (g : Game) (o : GO) : Nat :=
  (((g.ext suspendFlagTag).head?).bind List.head?).map Int.toNat
    |>.bind (fun flag => (o.p.kwp.find? (·.1 == flag)).map Prod.snd) |>.getD 0

def suspendEntry (g : Game) (id : Nat) : Game :=
  match objById g id with
  | none => g
  | some o =>
    if o.zone != .exile || suspendEntryCount g o == 0 then g else
      let applyCounters := addTime id (suspendEntryCount g o)
      { g with
        objs := g.objs.map applyCounters
        ext := entryCounterExt (applyCounters o).p g.ext }

private theorem suspendEntry_map (g : Game) (id : Nat) {α : Type} (f : GO → α)
    (kept : ∀ o n, f (addTime id n o) = f o) :
    (suspendEntry g id).objs.map f = g.objs.map f := by
  unfold suspendEntry
  split
  · rfl
  · split
    · rfl
    · simp [List.map_map, Function.comp_def, kept]

theorem suspendEntry_ext_other (g : Game) (id tag : Nat) (other : tag ≠ counterStampTag) :
    (suspendEntry g id).ext tag = g.ext tag := by
  unfold suspendEntry
  split
  · rfl
  · split
    · rfl
    · simp [other]

theorem suspendEntry_count (g : Game) (id : Nat) (o : GO) (hx : o ∈ g.objs)
    (found : objById g id = some o) (exiled : o.zone = .exile) (same : o.p.id = id)
    (positive : suspendEntryCount g o ≠ 0) :
    ∃ after ∈ (suspendEntry g id).objs, after.p.id = id ∧ after.zone = .exile ∧
      timeN after = timeN o + suspendEntryCount g o := by
  let updated := addTime id (suspendEntryCount g o) o
  refine ⟨updated, ?_, (addTime_kept _ _ _).1.trans same,
    (addTime_kept _ _ _).2.1.trans exiled, addTime_n _ _ _ same⟩
  simpa [suspendEntry, found, exiled, positive, updated] using
    List.mem_map_of_mem (f := addTime id (suspendEntryCount g o)) hx

/-- W2c (702.62a, 702.143a): what the special action leaves besides the exiled card (R31 saG): kind 2
(suspend) gives no later cast permission (it is cast by its own trigger); kind 3 (foretell) exiles the
card face down (406.3: a face-down exiled card, pile key (turn tag, 143)) and its owner may look at it
(406.4); the other kinds as R31. Suspend counters stay on the new exile identity. -/
def saK (kind owner : Nat) (g0 g1 : Game) : Game :=
  let withCounters := if kind = 2 then suspendEntry g1 g0.fresh else g1
  { g1 with objs := withCounters.objs, ext := withCounters.ext,
            lcast := if kind = 2 then g0.lcast else g1.lcast,
            lcastT := if kind = 2 then g0.lcastT else g1.lcastT,
            dpile := if kind = 3 then (g0.fresh, g0.cleanups, 143) :: g1.dpile else g1.dpile,
            dlook := if kind = 3 then (owner, g0.fresh) :: g1.dlook else g1.dlook }

theorem saK_ext_other (kind owner : Nat) (g0 g1 : Game) (tag : Nat) (other : tag ≠ counterStampTag) :
    (saK kind owner g0 g1).ext tag = g1.ext tag := by
  by_cases suspend : kind = 2
  · simp [saK, suspend, suspendEntry_ext_other, other]
  · simp [saK, suspend]

theorem saK_ok (kind owner : Nat) (g0 g1 : Game) (c : CS) (h : Inv (setGame g1 c)) (h6 : Valid₆ (setGame g1 c).ps.s) :
    Inv (setGame (saK kind owner g0 g1) c) ∧ Valid₆ (setGame (saK kind owner g0 g1) c).ps.s :=
  by
    have frame : ∀ {α : Type} (f : GO → α),
        (∀ o n, f (addTime g0.fresh n o) = f o) →
        (saK kind owner g0 g1).objs.map f = g1.objs.map f := by
      intro α f kept
      by_cases suspend : kind = 2
      · simpa [saK, suspend] using suspendEntry_map g1 g0.fresh f kept
      · simp [saK, suspend]
    have ids := frame (fun o => (o.p.id, o.zone)) fun o n =>
      Prod.ext (addTime_kept _ _ _).1 (addTime_kept _ _ _).2.1
    have zones := frame zt fun o n =>
      Prod.ext (addTime_kept _ _ _).2.1 (addTime_kept _ _ _).2.2.1
    exact ⟨setGame_inv _ (setGame g1 c) h ids rfl zones,
      v6_of_back (setGame g1 c).ps.s _ (keeps_of_map _ _ ids.symm) (fun x hx _ => hx) h6⟩

/-- 107.3/700.2 (W2): the cast writes the row [spell id, X, mode] (ext 55) as it goes through, so the
permanent the spell becomes, its delayed triggers and anything reading the spell find the X and the mode
chosen for it (107.3e/m/n, 202.3e) -/
def xR (md x : Nat) (R : Rules) : Rules :=
  { R with castExt := fun nm alt sp =>
      R.castExt nm alt sp ++ [(55, [Int.ofNat sp, Int.ofNat x, Int.ofNat md])] ++
        (if R.modalSpell nm then [(modalCastTag, [(sp : Int)])] else []) }

/-- 602.5b: activating ability k of object src again would exceed its per-turn limit; 606.3: a
loyalty ability of a permanent one of whose loyalty abilities was activated this turn; W2 (702.61a/b):
while a spell with split second is on the stack, no spell is cast and no non-mana ability is activated
(mana abilities are the separate `.mana` move; special actions are other inputs) -/
def actBlocked (R : Rules) (s : FC) : Move → Bool
  | .act _ src k _ =>
    (match findBf s.cc.c.ps.s.g src with
    | some o => match (abNow R.ab s.cc.c.ps.s.g o.p)[k]? with
      | some ab => (match ab.perTurn with
        | some n => decide (n ≤ (s.acts.filter (· == (src, k))).length)
        | none => false) || (ab.loy.isSome && loyUsed R s o src)
      | none => false
    | none =>
      let g := s.cc.c.ps.s.g
      (objById g src).any fun o => (o.zone == .hand || o.zone == .graveyard || o.zone == .command) &&
        ((abNow R.ab g o.p)[k]?.any (fun a => a.perTurn.any (fun n =>
          decide (n ≤ (s.acts.filter (· == (src, k))).length))) || !R.actWhen o k s.pos g)) ||
    ssOn s.cc.c.ps.s.g ||
    (match findBf s.cc.c.ps.s.g src with   -- W2b: the ability's own timing window / condition (506.8g, 702.142a)
    | some o => !R.actWhen o k s.pos s.cc.c.ps.s.g
    | none => false)
  | .cast _ card =>
    ssOn s.cc.c.ps.s.g ||
      (objById s.cc.c.ps.s.g card).any (fun o => o.prepareSource.isSome)
  | _ => false

/-- 602.2b -> 601.2c: an activation whose chosen targets (tgt) fail the loop's target rule, source
= the ability's object, is illegal (727: nothing happens) -/
def actTgtBad (legal : Game → Tgt → Bool) (tgt : (Nat × Nat) → List Tgt) (g : Game) : Move → Bool
  | .act _ src k _ => !(tgt (src, 2 * k + 1)).all (legalG legal g src)
  | _ => false

/-- The event proposals for the built-in, object-based costs of an activation. -/
def activationCostProhibited (g : Game) (src : Nat) (a : Ab) (cs : List Nat) : Bool :=
  let tap := fun i on => ReplGame.costProhibited g (.tap i on)
  let sac := fun i => ReplGame.costProhibited g (.move i .battlefield .graveyard {})
  (a.tapC && tap src true) || (a.untapC && tap src false) ||
    (crewCs a cs).any (fun i => tap i true) || (a.sacC && sac src) || (sacOs a cs).any sac ||
    a.loy.any (fun n =>
      if n > 0 then ReplGame.costProhibited g (.prim src (.loy src n.toNat))
      else n < 0 && ReplGame.costProhibited g (.prim src (.unctr src loyCK (-n).toNat)))

def exileCastQualityTag : Nat := 134

/-- 406.3b: for a permission limited by qualities, check that the caster
may see the exiled card and its resulting spell meets a stored restriction.
An entry names [player, object, required types, required colors, name or -1].
Zero masks impose no requirement on that characteristic. -/
def exileCastQualityOK (g : Game) (player : Nat) (card : GO) : Bool :=
  if card.zone != .exile || !downNow g card.p.id then true else
    let limits := (g.ext exileCastQualityTag).filterMap fun row =>
      match row with
      | [who, id, types, colors, name] =>
        if who == (player : Int) && id == (card.p.id : Int) then some (types, colors, name) else none
      | _ => none
    limits.isEmpty ||
      (g.dlook.contains (player, card.p.id) &&
        limits.any (fun (types, colors, name) =>
          let result := (stackCard g card (some player)).p
          (result.ctype &&& types.toNat) == types.toNat &&
            (result.color &&& colors.toNat) == colors.toNat &&
            (name < 0 || (result.name : Int) == name)))

/-- 702.5a: an Aura cast face up must announce one target that meets its
enchant restriction. Permanent restrictions see the layered battlefield. -/
def auraTargetsOK (s : WG) (card : GO) (caster : Nat) (faceDown : Bool) (targets : List Tgt) : Bool :=
  let g := s.g
  let aura := { card.p.printed with ctrl := caster }
  if faceDown || !aura.aura then true else
    match targets with
    | [target] =>
      enchantTargetOK g (fun host =>
        let resolved := layo s.tyOf s.ty s.pt g host
        let now := UNow.uNow g.tbase g host host.p.id
        { resolved.p with ctrl := now.ctrl, kw := now.kw, color := now.col }) aura target
    | _ => false

/-- Distinct inputs for the caster's choice of opponent and that
opponent's subsequent choice of mode, indexed by the proposed spell id. -/
def castChoiceOpponentKey (spell : Nat) : Nat := 2 ^ 45 + 2 * spell

def castOpponentModeKey (spell : Nat) : Nat := castChoiceOpponentKey spell + 1

def castChoiceOpponent (g : Game) (caster : Nat) : Option Nat :=
  let eligible := fun (state : Game) seat =>
    opposingTeam state caster seat && (state.pls[seat]?).any (fun player => !player.lost)
  let selected := pickC g caster (castChoiceOpponentKey g.fresh) false g.pls.length g.pls.length eligible
  if eligible g selected then some selected else none

/-- If the card gives this choice to an opponent, the announced mode
must match that opponent's input. The caster supplies the opponent seat. -/
def opponentModeOK (R : Rules) (g : Game) (caster name mode : Nat) (faceDown : Bool) : Bool :=
  faceDown || !R.opponentChoosesMode name ||
    (castChoiceOpponent g caster).any (fun opponent => g.picks (opponent, castOpponentModeKey g.fresh) == mode)

/-- The selected opponent submits the number of targets at index zero,
then one entry for each target in announcement order. -/
def castOpponentTargetKey (spell index : Nat) : Nat :=
  let diagonal := spell + index
  2 ^ 46 + diagonal * (diagonal + 1) / 2 + index

def castTargetCode : Tgt → Nat
  | .pl seat => 2 * seat
  | .obj id => 2 * id + 1

def opponentTargetsOK (R : Rules) (g : Game) (caster name : Nat) (targets : List Tgt)
    (faceDown : Bool) : Bool :=
  faceDown || !R.opponentChoosesTargets name ||
    (castChoiceOpponent g caster).any (fun opponent =>
      g.picks (opponent, castOpponentTargetKey g.fresh 0) == targets.length &&
        targets.zipIdx.all (fun (target, index) =>
          g.picks (opponent, castOpponentTargetKey g.fresh (index + 1)) == castTargetCode target))

/-- Aftermath's zone restriction applies to the selected half even
when a separate effect would otherwise allow its cast. -/
def aftermathCastBlocked (R : Rules) (g : Game) (card : Nat) : Bool :=
  (objById g card).any fun o => R.aftermath o.p.name && o.zone != .graveyard

/-- Check the declared object costs supplied by the casting rules. These are
the same IDs that `xsCast` reads from the proposed spell's future ID. -/
def castCostProhibited (R : Rules) (g : Game) (pl card : Nat) : Bool :=
  let controlled := fun i => (findBf g i).any (·.p.ctrl == pl)
  aftermathCastBlocked R g card || epicCastBanned g pl || decide (R.table.n ≤ pl) ||
  (R.xsac g g.fresh).any (fun i => controlled i &&
      ReplGame.costProhibited g (.move i .battlefield .graveyard {})) ||
  (R.xret g g.fresh).any (fun i => controlled i &&
      ReplGame.costProhibited g (.move i .battlefield .hand {})) ||
  (R.xexi g g.fresh).any (fun i => i != card && g.objs.any (exQ pl i) &&
      ReplGame.costProhibited g (.move i .graveyard .exile {}))

@[simp] theorem castCostProhibited_ckR (R : Rules) (o : GO) (g : Game) (pl card : Nat) :
    castCostProhibited (ckR R o) g pl card = castCostProhibited R g pl card := rfl

/-- Check the chosen costs before applying the move or spending mana. -/
def moveCostProhibited (R : Rules) (g : Game) : Move → Bool
  | .act pl src k cs =>
    match findBf g src with
    | some o => (abNow R.ab g o.p)[k]?.any (fun a => activationCostProhibited g src a cs)
    | none => (findHG g pl src).any fun o =>
      (abNow R.ab g o.p)[k]?.any fun a =>
        a.zk != 2 && a.zk != 3 && a.zk != 4 &&
          if o.zone == .hand && (ReplGame.discardMadness g src).isSome then
            match ReplGame.discardCostEvent g src with
            | .prohibited => true
            | _ => false
          else ReplGame.costProhibited g (.move src o.zone (selfZ a) {})
  | .mana _ src k _ =>
    (findBf g src).any fun o =>
      (abNow R.mab g o.p)[k]?.any (fun a => a.tapC && ReplGame.costProhibited g (.tap src true))
  | .cast pl card => castCostProhibited R g pl card ||
      (findCast g pl card).any (fun o => o.lay == Lay.split || o.lay == Lay.fuse ||
        !exileCastQualityOK g pl o || R.opponentChoosesMode o.p.name || R.opponentChoosesTargets o.p.name ||
        !(activeHybridSymbols R g pl card o.p.name false none).isEmpty)
  | _ => false

@[simp] theorem pass_cost_not_prohibited (R : Rules) (g : Game) :
    moveCostProhibited R g .pass = false := rfl

/-- 115.6 / 602.2b: card data may constrain the number of activated
ability targets to an inclusive interval. -/
def actTargetCountOK (R : Rules) (name ability count : Nat) : Bool :=
  (R.actTargetRange name ability).all (fun bounds => decide (bounds.1 ≤ count ∧ count ≤ bounds.2))

/-- 602.2b: refuse a target count outside the ability's range or a
repeated target within one instance of the word "target". -/
def activationOpponentTag : Nat := 199

private def activationOpponentRow (g : Game) (row : List Int) : Game :=
  { g with ext := fun tag => if tag = activationOpponentTag then row :: g.ext tag else g.ext tag }

/-- 602.3: the printed activation delegates target selection. -/
def markActivationOpponentTargets (g : Game) (name slot : Nat) : Game :=
  activationOpponentRow g [0, (name : Int), (slot : Int)]

private def activationOpponentEligible (g : Game) (controller opponent : Nat) : Bool :=
  opposingTeam g controller opponent && liveP g opponent && combatSeatInRange g controller opponent

/-- The controller selects an opponent for this proposal. A later
selection supersedes submitted targets for an earlier proposal. -/
def chooseActivationOpponent (g : Game) (entry controller source slot opponent : Nat) : Game :=
  if activationOpponentEligible g controller opponent then
    activationOpponentRow g [1, Int.ofNat (g.ext activationOpponentTag).length,
      (entry : Int), (controller : Int), (source : Int), (slot : Int), (opponent : Int)]
  else g

private def activationOpponent (g : Game) (entry controller source slot : Nat) : Option (Nat × Nat) :=
  (g.ext activationOpponentTag).findSome? fun
    | [1, proposal, uid, payer, object, index, chooser] =>
      if uid == (entry : Int) && payer == (controller : Int) &&
        object == (source : Int) && index == (slot : Int) then some (proposal.toNat, chooser.toNat) else none
    | _ => none

/-- Only the selected live opponent can submit targets for a pending
proposal. The targets still go through the normal legality checks. -/
def submitActivationOpponentTargets (g : Game) (entry controller source slot opponent : Nat)
    (targets : List Tgt) : Game :=
  match activationOpponent g entry controller source slot with
  | some (proposal, chooser) =>
    if chooser == opponent && activationOpponentEligible g controller opponent then
      activationOpponentRow g ([2, (proposal : Int)] ++ targets.map (fun target => (castTargetCode target : Int)))
    else g
  | none => g

def activationOpponentTargetsOK (g : Game) (entry controller source name slot : Nat)
    (targets : List Tgt) : Bool :=
  !(g.ext activationOpponentTag).contains [0, (name : Int), (slot : Int)] ||
    (activationOpponent g entry controller source slot).any fun (proposal, opponent) =>
      activationOpponentEligible g controller opponent &&
        ((g.ext activationOpponentTag).findSome? fun
          | 2 :: key :: targets => if key == (proposal : Int) then some targets else none
          | _ => none) == some (targets.map fun target => (castTargetCode target : Int))

def actOpponentChoiceBad (s : FC) (tgt : (Nat × Nat) → List Tgt) : Move → Bool
  | .act player source slot _ =>
    let waiting := s.cc.c.ps.s
    let g := waiting.g
    ((findBf g source).orElse (fun _ => findHG g player source)).any fun o =>
      !activationOpponentTargetsOK g waiting.efresh player source (l1 g o.p).name slot (tgt (source, 2 * slot + 1))
  | _ => false

@[simp] theorem actOpponentChoiceBad_pass (s : FC) (tgt : (Nat × Nat) → List Tgt) :
    actOpponentChoiceBad s tgt .pass = false := rfl

def actGrpBad (R : Rules) (g : Game) (tgt : (Nat × Nat) → List Tgt) : Move → Bool
  | .act pl src k _ =>
    match (findBf g src).orElse (fun _ => findHG g pl src) with
    | some o =>
      let chosen := tgt (src, 2 * k + 1)
      !actTargetCountOK R o.p.name k chosen.length || !tgroupsOK (R.atinst o.p.name k) chosen
    | none => false
  | _ => false

/-- 602.2b -> 601.2c: the targets an activation input chose (tg), else the default choice -/
def actTg (tgt : (Nat × Nat) → List Tgt) (tg : Option (List Tgt)) : (Nat × Nat) → List Tgt :=
  match tg with
  | some ts => fun _ => ts
  | none => tgt

/-- 113.7a/601.2c: an activation's record (fresh entry id, its stack key, its targets) goes in
before the move; if nothing was put, the next sync drops it (it is the newest of its key) -/
def preAct (s : FC) (ts : (Nat × Nat) → List Tgt) : Move → FC
  | .act player src k _ =>
    let w := s.cc.c.ps.s
    let entries := syncE w.stack w.etg
    { s with cc := { s.cc with c := { s.cc.c with ps := { s.cc.c.ps with s := { w with
        etg := (w.efresh, (src, 2 * k + 1), ts (src, 2 * k + 1)) :: entries,
        eControllers := (w.efresh, player) :: (w.eControllers.filter (fun row => entries.any (·.1 == row.1))),
        eActivationX := w.eActivationX.filter (fun row => entries.any (·.1 == row.1)),
        eCrewMembers := w.eCrewMembers.filter (fun row => entries.any (·.1 == row.1)),
        eAbilityCopies := w.eAbilityCopies.filter (fun id => entries.any (·.1 == id)),
        eCopiedCrewReferences := w.eCopiedCrewReferences.filter (fun row => entries.any (·.1 == row.1)),
        efresh := w.efresh + 1 } } } } }
  | _ => s

/-- 603.3d: record pl's target choices for their own future triggers (log index not yet reached) -/
def setTch (c : CS) (pl : Nat) (tc : List (Nat × List Tgt)) : CS :=
  { c with ps := { c.ps with s := { c.ps.s with tch :=
      (tc.filter (fun x => c.ps.s.plog.length ≤ x.1)).map (fun x => (x.1, pl, x.2)) ++ c.ps.s.tch } } }

/-- The chosen alternative is the card's Sneak cost. -/
def sneakChosen (g : Game) (name : Nat) (alternative : Option Nat) : Bool :=
  alternative.any fun index => (g.ext KwSneak.sneakCardTag).any
    (fun row => row.take 2 == [Int.ofNat name, Int.ofNat index])

/-- 509.1h: removing the last blocker does not make its attacker
unblocked. Use declarations from this combat as well as live blockers. -/
def sneakBlocked (s : FC) (attacker : Nat) : Bool :=
  let combat := s.cc.c.ps.s.g.evs.reverse.takeWhile fun
    | .begin 4 _ => false
    | _ => true
  let latest := combat.findSome? fun
    | .becomesBlocked id => if id == attacker then some true else none
    | .unblocked id => if id == attacker then some false else none
    | _ => none
  s.cc.blk.any (·.2 == attacker) || latest.getD false

/-- 702.190a: the first chosen return cost is the creature used for
Sneak. It must still be an unblocked creature controlled by the caster. -/
def sneakCastOK (R : Rules) (s : FC) (player name : Nat) (alternative : Option Nat) : Bool :=
  let g := s.cc.c.ps.s.g
  !sneakChosen g name alternative ||
    (s.pos.step == .blockers && seatAllowed g s.pos.active player && s.cc.blocksDeclared &&
      ((R.xret g g.fresh).head?).any (fun attacker =>
        s.cc.atk.contains attacker && !sneakBlocked s attacker &&
        (findBf g attacker).any (fun object =>
          let live := UNow.uNow g.tbase g object object.p.id
          live.ctrl == player && live.ty.cre &&
            !(g.out.any (·.1 == attacker)) && object.p.ctrl == player)))

theorem sneak_needs_blocker_step (R : Rules) (s : FC) (player name : Nat) (alternative : Option Nat)
    (chosen : sneakChosen s.cc.c.ps.s.g name alternative = true)
    (allowed : sneakCastOK R s player name alternative = true) :
    s.pos.step = .blockers := by
  simp only [sneakCastOK, chosen, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at allowed
  exact allowed.1.1.1

theorem sneak_needs_unblocked_attacker (R : Rules) (s : FC) (player name : Nat)
    (alternative : Option Nat)
    (chosen : sneakChosen s.cc.c.ps.s.g name alternative = true)
    (allowed : sneakCastOK R s player name alternative = true) :
    seatAllowed s.cc.c.ps.s.g s.pos.active player = true ∧ s.cc.blocksDeclared = true ∧
    ∃ attacker, (R.xret s.cc.c.ps.s.g s.cc.c.ps.s.g.fresh).head? = some attacker ∧
      s.cc.atk.contains attacker = true ∧ sneakBlocked s attacker = false := by
  simp only [sneakCastOK, chosen, Bool.not_true, Bool.false_or, Bool.and_eq_true] at allowed
  obtain ⟨⟨⟨_, turn⟩, declared⟩, paid⟩ := allowed
  refine ⟨turn, declared, ?_⟩
  cases cost : (R.xret s.cc.c.ps.s.g s.cc.c.ps.s.g.fresh).head? with
  | none => simp [cost] at paid
  | some attacker =>
    simp only [cost, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at paid
    exact ⟨attacker, rfl, paid.1.1, paid.1.2⟩

theorem sneak_gate_normal (R : Rules) (s : FC) (player name : Nat) :
    sneakCastOK R s player name none = true := rfl

def conspireChoiceTag : Nat := 150

/-- Record the two creatures chosen for one Conspire cost of the
spell about to be cast. The cast input checks that they can pay. -/
def chooseConspire (index first second : Nat) : SAct :=
  { e := fun _ g tag =>
      if tag = conspireChoiceTag then
        [Int.ofNat g.fresh, Int.ofNat index, Int.ofNat first, Int.ofNat second] :: g.ext tag
      else g.ext tag }

def conspireAdditions (o : GO) (adds : List Nat) : List Nat :=
  adds.filter fun index => o.p.kwp.contains (conspireFlag, index)

def conspirePayers (g : Game) (o : GO) (adds : List Nat) : List Nat :=
  (conspireAdditions o adds).flatMap fun index =>
    ((g.ext conspireChoiceTag).findSome? fun
      | [spell, cost, first, second] =>
        if spell == Int.ofNat g.fresh && cost == Int.ofNat index && 0 ≤ first && 0 ≤ second then
          some [first.toNat, second.toNat]
        else none
      | _ => none).getD []

/-- Each paid instance requires its own two untapped creatures, each
sharing at least one color with the spell. A creature cannot pay twice. -/
def conspireCastOK (R : Rules) (g : Game) (o : GO) (player : Nat) (adds payers : List Nat) (fd : Bool) : Bool :=
  let count := (conspireAdditions o adds).length
  count == 0 || (!fd && payers.length == 2 * count && decide payers.Nodup &&
    payers.all (fun id => (findBf g id).any fun creature =>
      let live := UNow.uNow g.tbase g creature creature.p.id
      live.ty.cre && live.ctrl == player && !(g.out.any (·.1 == id)) &&
        !creature.p.tapped && !(R.xcast.h g o.p.name creature).p.tapped &&
        (live.col &&& colNow g o.p) != 0 &&
        !ReplGame.costProhibited g (.tap id true)))

/-- Apply the chosen taps atomically alongside the cast's other
in-place costs. The cast gate validates the full selection first. -/
def conspireRules (R : Rules) (payers : List Nat) : Rules :=
  { R with xcast := {
      h := fun g name object =>
        let paid := R.xcast.h g name object
        if payers.contains object.p.id then { paid with p := { paid.p with tapped := true } } else paid
      hh := by
        intro g name object
        dsimp only
        split <;> exact R.xcast.hh g name object } }

theorem conspire_payer_tapped (R : Rules) (g : Game) (payers : List Nat)
    (o : GO) (name : Nat) (chosen : payers.contains o.p.id = true) :
    ((conspireRules R payers).xcast.h g name o).p.tapped = true := by
  simp only [conspireRules, chosen, ite_true]

theorem conspire_costs_distinct (R : Rules) (g : Game) (o : GO) (player : Nat)
    (adds payers : List Nat) (fd : Bool) (selected : (conspireAdditions o adds).length ≠ 0)
    (legal : conspireCastOK R g o player adds payers fd = true) :
    payers.Nodup ∧ payers.length = 2 * (conspireAdditions o adds).length := by
  simp only [conspireCastOK, Bool.or_eq_true, beq_iff_eq, selected, false_or, Bool.and_eq_true,
    decide_eq_true_eq] at legal
  exact ⟨legal.1.2, legal.1.1.2⟩

/-- R57 (702.190b, 508.4): the ext 23 row [spell id, kind, target] for an attacking creature returned
as the cast's cost part (Rules.xret), its defender read from the combat record before the cast -/
def snkRow (dfd : Nat → ATgt) (sp a : Nat) : List Int :=
  match dfd a with
  | .pl n => [Int.ofNat sp, 0, Int.ofNat n] | .pw n => [Int.ofNat sp, 1, Int.ofNat n] | .battle n => [Int.ofNat sp, 2, Int.ofNat n]

/-- the rows written at cast for spell sp: one per attacking creature returned by the cast's
Rules.xret cost part, tagged 23 -/
def snkRows (s : FC) (R : Rules) (sp : Nat) : List (Nat × List Int) :=
  ((R.xret s.cc.c.ps.s.g sp).filter s.cc.atk.contains).map (fun a => (23, snkRow s.cc.dfd sp a))

/-- the cast's card-data rows (Rules.castExt, written by castMark only when the cast goes through)
plus the defender rows read from the combat record of the state before the cast -/
def snkR (s : FC) (R : Rules) : Rules :=
  { R with castExt := fun nm alt sp => R.castExt nm alt sp ++ snkRows s R sp }


/-- record an activation that happened (the stack grew) -/
def recAct (s r : FC) : Move → List (Nat × Nat)
  | .act _ src k _ => if s.cc.c.ps.s.stack.length < r.cc.c.ps.s.stack.length then (src, k) :: s.acts else s.acts
  | _ => s.acts

/-- 508.1: evaluate the whole declaration before changing combat.
Creatures already attacking entered combat separately and cannot be declared again. -/
def attackProposalOK (n : Nat) (s : FC) (as : List (Nat × ATgt)) : Bool :=
  let g := s.cc.c.ps.s.g
  let ap := s.pos.active
  let canAttack := eligible g ap
  !s.cc.attacksDeclared && decide ((as.map (·.1)).Nodup) &&
    as.all (fun x => canAttack.contains x.1 && !s.cc.atk.contains x.1 &&
      (atkTgtOK g s.cc.prot n ap x.2 &&
        (reselectionMatchesChosenDefender s.cc x.2 && combatTargetInRange s.cc x)))

def blockCapacityTag : Nat := 178

/-- Rows store a blocker's extra capacity. A negative amount allows
any number of blocks. With no grants, a creature can block one attacker. -/
def blockCapacity (g : Game) (blocker : Nat) : Option Nat :=
  let grants := (g.ext blockCapacityTag).filterMap fun row =>
    match row with
    | [id, extra] => if id == (blocker : Int) then some extra else none
    | _ => none
  if grants.any (fun extra => extra < 0) then none else some (1 + (grants.map Int.toNat).sum)

def blockCapacityOK (g : Game) (blocks : List (Nat × Nat)) : Bool :=
  blocks.all fun (blocker, _) =>
    match blockCapacity g blocker with
    | none => true
    | some limit => (blocks.filter (fun pair => pair.1 == blocker)).length ≤ limit

/-- 509.1: a combined blocker declaration cannot be repeated, contain the
same pair twice, or lose any proposed pair to the modeled restrictions. -/
def blockProposalOK (s : CC) (B : List (Nat × Nat)) : Bool :=
  !s.blocksDeclared && decide B.Nodup && decide (blkDecl s B = B) && blockCapacityOK s.c.ps.s.g B

theorem blockProposal_respects_capacity (s : CC) (blocks : List (Nat × Nat)) (blocker attacker limit : Nat)
    (accepted : blockProposalOK s blocks = true) (chosen : (blocker, attacker) ∈ blocks)
    (capacity : blockCapacity s.c.ps.s.g blocker = some limit) :
    (blocks.filter (fun pair => pair.1 == blocker)).length ≤ limit := by
  have legal : blockCapacityOK s.c.ps.s.g blocks = true := by
    simp only [blockProposalOK, Bool.and_eq_true] at accepted
    exact accepted.2
  have bound := List.all_eq_true.mp legal (blocker, attacker) chosen
  simpa [capacity] using bound

/-- A damage input must be legal for the current strike step before
the loop consumes that step. An empty assignment is legal only if the
eligible creatures have no damage they must assign. -/
def damageProposalOK (s : CC) (assignments : List (Nat × Tgt × Nat)) : Bool :=
  let dealers := stepDealersC s
  decide (s.stage < 2) &&
    if assignments.isEmpty then
      amountsOKC s.c.ps.s.g dealers s.atk s.blk (combatDamageDestination s) []
    else fightAsgC s dealers assignments == assignments

/-- In a shared-team turn, the attacking side announces damage first. -/
def damageAnnouncementsOK (s : CC) (assignments : List (Nat × Tgt × Nat)) : Bool :=
  !teamTurns s.c.ps.s.g ||
    ((assignments.dropWhile fun row => s.atk.contains row.1).all fun row => !s.atk.contains row.1)

def singleDefenderCombatTag : Nat := 176

def withSingleDefenderCombat (g : Game) (enabled : Bool) : Game :=
  { g with ext := fun tag =>
      if tag == singleDefenderCombatTag then if enabled then [[1]] else [] else g.ext tag }

def combatDefenderChoiceKey : Nat := 2 ^ 47

def combatDefenderCandidates (g : Game) (ap : Nat) : List Nat :=
  (List.range g.pls.length).filter fun seat =>
    opposingTeam g ap seat && liveP g seat && combatSeatInRange g ap seat

/-- Entering a combat with the single-defender option stores a choice
among the active player's live opponents within range. A skipped step makes no choice. -/
def beginningCombatDefender (g : Game) (ap : Nat) (step : Step) (skipped : Bool) : Option Nat :=
  if step == .beginCombat && !skipped && !(g.ext singleDefenderCombatTag).isEmpty then
    let candidates := combatDefenderCandidates g ap
    let nominated := g.picks (ap, combatDefenderChoiceKey)
    if candidates.contains nominated then some nominated else candidates.head?
  else none

theorem beginningCombatDefender_is_candidate (g : Game) (ap defender : Nat) (step : Step)
    (skipped : Bool) (chosen : beginningCombatDefender g ap step skipped = some defender) :
    defender ∈ combatDefenderCandidates g ap := by
  unfold beginningCombatDefender at chosen
  split at chosen
  · dsimp only at chosen
    split at chosen
    · rename_i nominated
      cases chosen
      exact List.contains_iff_mem.mp nominated
    · exact List.mem_of_head? chosen
  · contradiction

theorem beginningCombatDefender_is_live_opponent (g : Game) (ap defender : Nat) (step : Step)
    (skipped : Bool) (chosen : beginningCombatDefender g ap step skipped = some defender) :
    defender < g.pls.length ∧ opposingTeam g ap defender = true ∧ liveP g defender = true := by
  have member := beginningCombatDefender_is_candidate g ap defender step skipped chosen
  simp only [combatDefenderCandidates, List.mem_filter, List.mem_range, Bool.and_eq_true] at member
  exact ⟨member.1, member.2.1.1, member.2.1.2⟩

theorem beginningCombatDefender_is_in_range (g : Game) (ap defender : Nat) (step : Step)
    (skipped : Bool) (chosen : beginningCombatDefender g ap step skipped = some defender) :
    combatSeatInRange g ap defender = true := by
  have member := beginningCombatDefender_is_candidate g ap defender step skipped chosen
  exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).2

/-- Firebending mana survives step changes inside one combat phase.
A skipped end-of-combat step must still empty it on leaving that combat. -/
def keepKOnAdvance (source destination : Step) (c : CS) : Nat → Nat :=
  keepK (inCombatS source &&
    (inCombatS destination && decide (destination ≠ .beginCombat) || decide (destination = .endCombat))) c

/-- 702.81a and 702.133a: retrace requires a land discard and jump-start
requires any card. The discard follows the permission used, including
when the caster pays a separate alternative cost. -/
def graveDiscardRequired (R : Rules) (g : Game) (pl card name : Nat)
    (alt : Option Nat) : Option Bool :=
  if gyUse R g pl card && !(graveCastChoice g pl card == some [Int.ofNat pl, Int.ofNat card, -1]) then
    match R.gyc name, gyPermissionAtCost R g pl card name alt with
    | some (none, exile), some (none, _) => some (!exile)
    | _, _ => none
  else none

def graveDiscardChoiceTag : Nat := 210

/-- The caster's choice row is [caster, graveyard card, hand card]. A
missing or malformed row cannot pay the cost. -/
def graveDiscardChoice (g : Game) (pl card : Nat) : Option Nat :=
  match (g.ext graveDiscardChoiceTag).find? (fun row => row.take 2 == [(pl : Int), (card : Int)]) with
  | some [_, _, .ofNat id] => some id
  | _ => none

def graveDiscardPayment (R : Rules) (g : Game) (pl id : Nat) (land : Bool) : Option EffI :=
  if land then
    qualifiedDiscardPayment g pl id (fun o => R.isLand o.p.name || o.p.ctype.testBit SB.CT.land)
  else discardPayment g pl id

/-- Jump-start checks the characteristics of the resulting spell. -/
def jumpStartSpellOK (g : Game) (spell : Nat) : Bool :=
  (findStack g spell).any fun o => (l1 g o.p).nonperm

inductive GraveCastPayment where
  | discard (land : Bool)
  | beam
  | prepared (source : Nat)

/-- A prepared copy clears its source designation when the cast commits.
The printed Beam me up permission wins the default matching graveyard slot
or is picked explicitly. -/
def graveCastRequired (R : Rules) (g : Game) (pl card name : Nat)
    (alt : Option Nat) : Option GraveCastPayment :=
  if let some source := (objById g card).bind GO.prepareSource then some (.prepared source)
  else if alt.isSome && R.beam name == alt && R.gyc name == some (alt, true) &&
      gyUse R g pl card &&
      (graveCastChoice g pl card).all (· == [Int.ofNat pl, Int.ofNat card, -2]) then
    some .beam
  else if R.aftermath name then none
  else (graveDiscardRequired R g pl card name alt).map .discard

/-- An aftermath spell cast from a graveyard carries its own exile
instruction independently of the permission that allowed the cast. -/
def graveCastReceipt (R : Rules) (g : Game) (pl card : Nat) (o : GO)
    (alt : Option Nat) : Option (Nat × Nat × Bool) :=
  if R.aftermath o.p.name && o.zone == .graveyard then some (pl, card, true)
  else gxOf R g pl card o.p.name alt

/-- The cost choice identifies a creature on the battlefield instead
of a card in the caster's hand. -/
def beamChoiceTag : Nat := 213

def graveCastPaymentChoice (g : Game) (pl card : Nat) : Option GraveCastPayment → Option Nat
  | some .beam =>
    (g.ext beamChoiceTag).findSome? fun
      | [.ofNat player, .ofNat spell, .ofNat creature] =>
        if player == pl && spell == card then some creature else none
      | _ => none
  | some (.prepared source) => some source
  | _ => graveDiscardChoice g pl card

def graveCastSpellOK (g : Game) (spell : Nat) : GraveCastPayment → Bool
  | .discard land => land || jumpStartSpellOK g spell
  | .beam => jumpStartSpellOK g spell
  | .prepared source =>
    (findStack g spell).any (fun o => o.copy && o.preparedLink.any (fun link => link.1 == source))

/-- Check the current creature and controller before resolving the
replacement step for the return cost. -/
def beamReturnOK (R : Rules) (g : Game) (pl id : Nat) : Bool :=
  (findBf g id).any fun o =>
    let now := UNow.uNow g.tbase g o id
    now.ctrl == pl && ({ o.p with ctype := now.ty.ctype, creatureOrBattle := now.ty.cre } : SB.Perm).isCreature &&
      R.canBeam g o

def graveCastPayment (R : Rules) (g : Game) (pl id : Nat) : GraveCastPayment → Option EffI
  | .discard land => graveDiscardPayment R g pl id land
  | .prepared source => some (.desig source CR.Gm.preparedDesignation false)
  | .beam =>
    if beamReturnOK R g pl id then
      resolveWardPart g (.move id .battlefield .hand {}) (.leave id .hand) (returnPart id)
    else none

theorem graveCastPayment_legal (R : Rules) (g : Game) (pl id : Nat)
    (kind : GraveCastPayment) (effect : EffI) (paid : graveCastPayment R g pl id kind = some effect) :
    PayE pl effect := by
  cases kind with
  | discard land =>
    cases land
    · exact discardPayment_payE _ _ _ _ paid
    · exact qualifiedDiscardPayment_payE _ _ _ _ _ paid
  | prepared source =>
    simp only [graveCastPayment, Option.some.injEq] at paid
    subst effect
    exact .unprepare source
  | beam =>
    by_cases allowed : beamReturnOK R g pl id = true
    · simp only [graveCastPayment, allowed, if_true] at paid
      exact resolveWardPart_payE _ _ _ _ _ (.returnPermanent _ _) (returnPart_payE _ _) _ paid
    · simp [graveCastPayment, allowed] at paid

/-- Commit a cast only after its spell reaches the stack and its costs
succeed. The cast and the additional payment share one trigger window. -/
def fcCastAct (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx)
    (ap pl card : Nat) (required : Option GraveCastPayment) (choice : Option Nat) (cc : CC) : Option CC :=
  let move := CMove.t (.base (.cast pl card))
  match required with
  | none =>
    let cast := capply R ctr cpy dest tgt legal X move cc
    if cast.c.ps.s.stack == (cc.c.ps.s.g.fresh, 0) :: cc.c.ps.s.stack then
      some (fcAfterMove R ctr cpy dest tgt legal X ap move cc cast)
    else none
  | some kind => do
    let id ← choice
    let cast := capply R ctr cpy dest tgt legal X move cc
    if !(cast.c.ps.s.stack == (cc.c.ps.s.g.fresh, 0) :: cc.c.ps.s.stack &&
        graveCastSpellOK cast.c.ps.s.g cc.c.ps.s.g.fresh kind) then none else
    let effect ← graveCastPayment R cast.c.ps.s.g pl id kind
    let paid := { cast with c := setGame (tokGone (effect.run cast.c.ps.s.g)) cast.c }
    some (fcAfterMove R ctr cpy dest tgt legal X ap move cc paid)

/-- A refused stack move cannot commit the cast or its payment. -/
theorem fcCastAct_no_push (R ctr cpy dest tgt legal X ap pl card required choice cc)
    (blocked : let move := CMove.t (.base (.cast pl card))
      (capply R ctr cpy dest tgt legal X move cc).c.ps.s.stack ≠
        (cc.c.ps.s.g.fresh, 0) :: cc.c.ps.s.stack) :
    fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = none := by
  dsimp only at blocked
  cases required <;> cases choice <;> simp [fcCastAct, blocked]

def fcstep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)
    (s : FC) (i : FIn) : FC :=
  let ap := s.pos.active
  let dp := (ap + 1) % R.table.n
  let cm := fun (m : CMove) => { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X ap m s.cc }
  if s.cc.c.ps.stepDone then
    if holdC R s then discStep R ctr cpy dest tgt legal X s i else
    let f := advStepX R (skipX R s X) a (fsOf s)
    -- 506.1: a new combat starts with no attackers, blocks or damage steps; 506.4/508.4: outside the
    -- combat steps nothing is attacking (joins made there are used up, never carried into combat)
    let cc0 := if f.pos.step = .attackers || f.pos.step = .blockers || f.pos.step = .damage || f.pos.step = .endCombat then s.cc
      else { c := s.cc.c, prot := s.cc.prot, joined := s.cc.c.ps.s.g.joinAtk.length,
             joinedB := s.cc.c.ps.s.g.joinBlk.length
             joinedR := s.cc.c.ps.s.g.reatk.length
             chosenCombatDefender := beginningCombatDefender f.ps.s.g f.pos.active f.pos.step f.ps.stepDone }
    let nextC := settleC R { s.cc.c with
      ps := f.ps
      pools := emptyPoolsK (keepKOnAdvance s.pos.step f.pos.step s.cc.c) s.cc.c.pools
      fireK := keepKOnAdvance s.pos.step f.pos.step s.cc.c }
    let nextCombat := prune { cc0 with c := nextC }
    let newTurn := f.pos.turn != s.pos.turn
    { pos := f.pos, again := f.again,
      cc := { nextCombat with retiredDef := rememberDefenders cc0 nextCombat },
      casts := if newTurn then 0 else s.casts,
      acts := if newTurn then [] else s.acts,
      dn := if f.pos.step == .untap && !skipsAt R a (fsOf s) then dayNightForStep R s else s.dn,
      turnNo := if newTurn then s.turnNo + 1 else s.turnNo }       -- 502.2/103.8: the counts start over each turn (lands: Game.tlands, reset by the turn transition)
  else match i with
    | .m mv tg =>
      if actBlocked R s mv || actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g mv || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) mv || moveCostProhibited R s.cc.c.ps.s.g mv ||
          actOpponentChoiceBad s (actTg (tgtC s tgt) tg) mv then s else                                                -- 602.5b
      let s1 := preAct s (actTg (tgtC s tgt) tg) mv
      let r := { s1 with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X ap (.t (.base mv)) s1.cc }; { r with casts := s.casts + newCasts ap mv s.cc.c.ps.s.g r.cc.c.ps.s.g, acts := recAct s r mv }
    | .attack as => if s.pos.step = .attackers ∧ attackProposalOK R.table.n s as = true then cm (.attackAt ap as) else s      -- 508.1
    | .block B => if s.pos.step = .blockers ∧ blockProposalOK s.cc B = true then cm (.block dp B) else s              -- 509.1
    | .fight asg =>
      if s.pos.step = .damage && damageAnnouncementsOK s.cc asg && damageProposalOK s.cc asg
      then cm (.fight dp asg) else s
    | .land i =>                                                                      -- 305.1
      if mayLandF R s i && ReplGame.moveOK s.cc.c.ps.s.g i (landOrigin R s i) .battlefield then   -- R8: the land move through the one step
        { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                         (landReady R s.cc (landActor R s i) i) }   -- landC counts it (Game.tlands)
      else s
    | .band bs => if s.pos.step = .attackers then cm (.band ap bs) else s            -- 702.22c
    | .discard _ => s                                                               -- only in cleanup (514.1)
    | .concede pl =>                                                                  -- 104.3a
      { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (concedeG s.cc.c.ps.s.g pl) s.cc.c } }
    | .order pl rk tc ch =>                                                          -- 603.3b, 603.3d, 608.2d
      { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setTch (setGame (setOrd s.cc.c.ps.s.g pl rk ch) s.cc.c) pl tc } }
    | .castC i md x tg alt adds dv fd =>                                             -- 601.2, 608.2g, 708.4
      match findCast (gyP R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i with   -- 601.3 (R35): or from the graveyard by its own permission
      | none => s
      | some o =>
        let printedXs := R.xs
        let R := ckR R o
        let accomplices := conspirePayers s.cc.c.ps.s.g o adds
        if exileCastQualityOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o &&
            auraTargetsOK s.cc.c.ps.s o (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) fd tg &&
            !castCostProhibited R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i &&
            gyChoiceOK R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name alt && choiceOK (resolutionCastRules (chR R fd) s.cc.c.ps.s.g
              (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg && costChoiceOK R o.p.name alt adds &&
            (divChoiceOK R o.p.name md tg dv &&
              fusedTargetsOK R s.cc.c.ps.s.g o fd (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) md tg) &&
            resolutionCastChoiceOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i x alt &&
            !legCastBad
              (setGame (gyP R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) s.cc.c)
              (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i &&   -- 205.4e (R21)
            (fdChoiceOK R fd (frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) o.p.name x alt &&
             (hybridCastChoicesOK R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name fd alt &&
               (opponentModeOK R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name md fd &&
                 opponentTargetsOK R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name tg fd))) &&
            altGate R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name alt &&
            ReplGame.castOK s.cc.c.ps.s.g o.p.id o.zone &&   -- R8 601.2a: the move to the stack through the one step (R9: and it stays a move to the stack)
            (castGate R s.cc.c.ps.s.g s.pos o.p.name md alt adds (frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i || fd) &&
             sneakCastOK R s (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name alt &&
             conspireCastOK R s.cc.c.ps.s.g o (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) adds accomplices fd) then   -- W2: split second (702.61a), mode/cost coupling (Rules.mOK)   -- 708.4 (R27); 601.2b game-state conditions on the alternative cost (R30)
          let timing := fun n => !(n == o.p.name && sneakChosen s.cc.c.ps.s.g o.p.name alt) &&
            sorcProposal R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o fd alt adds n
          let R := { R with cost := castAnnouncedCost R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name fd alt adds, sorc := sorcL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name timing }   -- W2: type-derived timing, flash by cost choice   -- 701.65a, 702.170d (R31)
          let pn := phyN (R.cost o.p.name) (phyCh s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i))   -- 107.4f (R44): Phyrexian symbols the caster pays with 2 life each (choice: ext row, phyCh)
          let R := { R with cost := fun n => phyC (R.cost n) (phyCh s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i)) }   -- the rest as coloured mana; no Phyrexian symbol: unchanged (phyC_default)
          let R := { R with cost := redCC (credCF R fd s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name) o.p.name R.cost }   -- R83 (GAPS 361): coloured 601.2f reductions (convoke colour, 702.51a) by 118.7; default: unchanged (redCC_default)
          let k := credFD R fd s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name + credAF R fd s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name alt + asAmt R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name   -- 601.2f reductions (R27), none face down (708.4, R28); 702.132a the assist helper's part (R35)
          let priceRules := resolutionCastRules R s.cc.c.ps.s.g
            (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name
          let ok := phyPaymentOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) pn && asOK (setGame (gyP R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) s.cc.c) (redC (credFD R fd s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name + credAF R fd s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name alt) o.p.name (costX priceRules o.p.name x) o.p.name) (asOf R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name) &&
            (Gm.cast (redC k o.p.name (costX priceRules o.p.name x)) R.sorc R.main (asGo (setGame (gyP R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) s.cc.c) (asOf R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name)) (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i).ps.s.g.fresh != s.cc.c.ps.s.g.fresh
          if ok then
            let caster := castPl s.cc.c.ps.s.g s.cc.c.ps.holder i
            let required := graveCastRequired R s.cc.c.ps.s.g caster i o.p.name alt
            match fcCastAct { rulesC s { R with xs := printedXs } with
              cost := redC k o.p.name (costX priceRules o.p.name x) } ctr cpy dest (tgtC { s with chs := (s.cc.c.ps.s.g.fresh, (md, x, tg)) :: s.chs } tgt) legal X ap caster i
                required (graveCastPaymentChoice s.cc.c.ps.s.g caster i required)
                { s.cc with c := fdIn (xR md x (snkR s (conspireRules R accomplices))) fd true o.p.name s.cc.c alt (costSpent (redC k o.p.name (costX priceRules o.p.name x) o.p.name) + asAmt R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name) adds (graveCastReceipt R s.cc.c.ps.s.g caster i o alt) (asOf R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name) ((castPl s.cc.c.ps.s.g s.cc.c.ps.holder i), pn) } with
            | none => s
            | some completed =>
                { s with
                  cc := completed,
                  chs := (s.cc.c.ps.s.g.fresh, (md, x, tg)) :: s.chs,
                  kicks := (s.cc.c.ps.s.g.fresh, adds) :: s.kicks,
                  dvs := (s.cc.c.ps.s.g.fresh, dv) :: s.dvs,
                  casts := if castPl s.cc.c.ps.s.g s.cc.c.ps.holder i == ap then s.casts + 1 else s.casts }
          else s
        else s
    | .protect who b pl => cm (.protect who b pl)                                           -- 310.9a
    | .up pl i =>                                                                     -- 116.2b, 708.8
      if seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl && upOK R s.cc.c.ps.s.g pl i && (upPay R s.cc.c pl i).isSome then
        { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                         (upReady R s.cc pl i) }
      else s
    | .exileSA pl i k =>                                                              -- 116.2, 702.170a/b, 702.143a/b (R31)
      match saFind R s.cc.c.ps.s.g pl i k with
      | some oa =>
        if seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl && saTime R s pl oa k && ReplGame.moveOK s.cc.c.ps.s.g i (saOrigin s.cc.c.ps.s.g i) .exile &&   -- W2: timing kind (Rules.exSAk); R8: the move through the one step
            (payS s.cc.c pl oa.2.1).isSome then
          { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                           { s.cc with c := setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } }
        else s
      | none => s
    | .sa pl k =>                                                                     -- 116.2 generic special action (item 0)
      if specialActionReady (R.sa k) s.pos s.cc.c pl then
        { s with cc := fcRound R ctr cpy dest tgt legal X ap s.cc   -- W4: what the action's events trigger is collected (603.2), then 117.5
                         { s.cc with c := specialActionApply (R.sa k) s.pos s.cc.c pl } }
      else s

def fcrun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (fcstep R ctr cpy dest tgt legal X a) s

/-- 508.5 and 805.10e: when advancing within combat prunes an attacker, keep the
defender from the previous combat state for abilities that still refer to it. -/
theorem fcstep_remembers_removed_attacker (R ctr cpy dest tgt legal X a) (s : FC)
    (i : FIn) (attacker : Nat) (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hstep : let p := (advStepX R (skipX R s X) a (fsOf s)).pos
      (p.step = .attackers || p.step = .blockers || p.step = .damage || p.step = .endCombat) = true)
    (hb : attacker ∈ s.cc.atk)
    (ha : attacker ∉ (fcstep R ctr cpy dest tgt legal X a s i).cc.atk) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.retiredDef.lookup attacker =
      some (blkDef s.cc attacker) := by
  simp only [fcstep, hd, hh, hstep, Bool.false_eq_true, ite_false, ite_true] at ha ⊢
  exact rememberDefenders_removed _ _ attacker hb ha

/-- 614.17b: the input is refused before the loop creates an activation
entry or spends any of the proposed payment. -/
theorem fcstep_cost_prohibited (R ctr cpy dest tgt legal X a) (s : FC) (mv : Move)
    (tg : Option (List Tgt)) (hd : s.cc.c.ps.stepDone = false)
    (h : moveCostProhibited R s.cc.c.ps.s.g mv = true) :
    fcstep R ctr cpy dest tgt legal X a s (.m mv tg) = s := by
  simp [fcstep, hd, h]

/-- 614.17b: if the chosen spell has a prohibited object cost, the cast
leaves the whole loop state untouched. -/
theorem castC_cost_prohibited (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat)
    (tg : List Tgt) (alt : Option Nat) (adds dv : List Nat) (fd : Bool)
    (hd : s.cc.c.ps.stepDone = false)
    (h : castCostProhibited R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  unfold fcstep
  simp only [hd, Bool.false_eq_true, ite_false]
  split
  · rfl
  · simp [h]

theorem epic_refuses_cast (R ctr cpy dest tgt legal X a) (s : FC) (id mode x : Nat)
    (targets : List Tgt) (alternate : Option Nat) (additional division : List Nat) (faceDown : Bool)
    (priority : s.cc.c.ps.stepDone = false)
    (banned : epicCastBanned s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder id) = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC id mode x targets alternate additional division faceDown) = s :=
  castC_cost_prohibited R ctr cpy dest tgt legal X a s id mode x targets alternate additional division faceDown
    priority (by simp [castCostProhibited, banned])

/-- 601.2h and 107.4f: an unavailable Phyrexian payment leaves the whole
proposal unchanged, including the stack and the mana pools. -/
theorem castC_phyrexian_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat)
    (tg : List Tgt) (alt : Option Nat) (adds dv : List Nat) (fd : Bool) (o : GO)
    (hd : s.cc.c.ps.stepDone = false)
    (hf : let g := s.cc.c.ps.s.g
      let pl := castPl g s.cc.c.ps.holder i
      findCast (gyP R g pl i) pl i = some o)
    (hp : let g := s.cc.c.ps.s.g
      let pl := castPl g s.cc.c.ps.holder i
      let price := castAnnouncedCost (ckR R o) g pl i o.p.name fd alt adds o.p.name
      phyPaymentOK g pl (phyN price (phyCh g pl)) = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  dsimp only at hf hp
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hf]
  split
  · simp [hp]
  · rfl

def FCOK (s : FC) : Prop := Inv s.cc.c ∧ Valid₆ s.cc.c.ps.s ∧ CombatOK s.cc

/-- Trigger collection and the priority window preserve the validity of a
completed move, including any changes made by its costs. -/
theorem fcAfterMove_ok (R ctr cpy dest tgt legal X ap m) (before after : CC)
    (hi : Inv after.c) (h6 : Valid₆ after.c.ps.s) :
    let result := fcAfterMove R ctr cpy dest tgt legal X ap m before after
    Inv result.c ∧ Valid₆ result.c.ps.s ∧ CombatOK result :=
  have rw := withEvs_ok after (moveEvents tgt m before after) hi h6
  have rp := tchPrune_ok R.trinst _ rw.1 rw.2
  have ra := annW_ok tgt legal _ rp.1 rp.2
  have r2 := fcRound_ok R ctr cpy dest tgt legal X ap before _ ra.1 ra.2
  have rp2 := tchPrune_ok R.trinst _ r2.1 r2.2
  have ra2 := annW_ok tgt legal _ rp2.1 rp2.2
  have r3 := fcRound_ok R ctr cpy dest tgt legal X ap _ _ ra2.1 ra2.2
  ⟨r3.1, r3.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩

theorem fcAct_ok (R ctr cpy dest tgt legal X ap m) (cc : CC)
    (hi : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    let result := fcAct R ctr cpy dest tgt legal X ap m cc
    Inv result.c ∧ Valid₆ result.c.ps.s ∧ CombatOK result := by
  have moved : Inv (capply R ctr cpy dest tgt legal X m cc).c ∧
      Valid₆ (capply R ctr cpy dest tgt legal X m cc).c.ps.s := by
    unfold capply; split
    · exact cmove_ok R ctr cpy dest tgt legal X m (costIn cc) hi h6
    · exact cmove_ok R ctr cpy dest tgt legal X m cc hi h6
  exact fcAfterMove_ok R ctr cpy dest tgt legal X ap m cc _ moved.1 moved.2

theorem fcCastAct_cases (R ctr cpy dest tgt legal X ap pl card required choice cc result)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result) :
    let move := CMove.t (.base (.cast pl card))
    let cast := capply R ctr cpy dest tgt legal X move cc
    result = fcAct R ctr cpy dest tgt legal X ap move cc ∨
      ∃ effect, PayE pl effect ∧
        result = fcAfterMove R ctr cpy dest tgt legal X ap move cc
          { cast with c := setGame (tokGone (effect.run cast.c.ps.s.g)) cast.c } := by
  cases required with
  | none =>
    let move := CMove.t (.base (.cast pl card))
    let cast := capply R ctr cpy dest tgt legal X move cc
    change (if cast.c.ps.s.stack == (cc.c.ps.s.g.fresh, 0) :: cc.c.ps.s.stack then
      some (fcAct R ctr cpy dest tgt legal X ap move cc) else none) = some result at success
    split at success
    · exact Or.inl (Option.some.inj success).symm
    · cases success
  | some kind =>
    cases choice with
    | none => cases success
    | some id =>
      let move := CMove.t (.base (.cast pl card))
      let cast := capply R ctr cpy dest tgt legal X move cc
      change (if !(cast.c.ps.s.stack == (cc.c.ps.s.g.fresh, 0) :: cc.c.ps.s.stack &&
          graveCastSpellOK cast.c.ps.s.g cc.c.ps.s.g.fresh kind) then none
        else (graveCastPayment R cast.c.ps.s.g pl id kind).bind fun effect =>
          some (fcAfterMove R ctr cpy dest tgt legal X ap move cc
            { cast with c := setGame (tokGone (effect.run cast.c.ps.s.g)) cast.c })) = some result at success
      split at success
      · cases success
      · cases paid : graveCastPayment R cast.c.ps.s.g pl id kind with
        | none => simp [paid] at success
        | some effect =>
          simp only [paid, Option.bind_some, Option.some.injEq] at success
          exact Or.inr ⟨effect, graveCastPayment_legal _ _ _ _ _ _ paid, success.symm⟩

theorem fcCastAct_ok (R ctr cpy dest tgt legal X ap pl card required choice cc result)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result)
    (hi : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv result.c ∧ Valid₆ result.c.ps.s ∧ CombatOK result := by
  rcases fcCastAct_cases R ctr cpy dest tgt legal X ap pl card required choice cc result success with
    rfl | ⟨effect, validEffect, rfl⟩
  · exact fcAct_ok R ctr cpy dest tgt legal X ap _ cc hi h6
  · let move := CMove.t (.base (.cast pl card))
    let cast := capply R ctr cpy dest tgt legal X move cc
    have validCast : Inv cast.c ∧ Valid₆ cast.c.ps.s :=
      cmove_ok R ctr cpy dest tgt legal X move (costIn cc) hi h6
    have payment := payChain_setGame_ok
      (.step effect _ _ validEffect (.refl _)) validCast.1 validCast.2
    exact fcAfterMove_ok R ctr cpy dest tgt legal X ap move cc _ payment.1 payment.2

/-- One accepted move preserves game and combat validity. -/
theorem fcAct_fcok (ctr cpy dest legal X) (ap : Nat) (s1 : FC) (h1 : FCOK s1) (R' : Rules) tg' (m : CMove) :
    FCOK { s1 with cc := fcAct R' ctr cpy dest tg' legal X ap m s1.cc } :=
  fcAct_ok R' ctr cpy dest tg' legal X ap m s1.cc h1.1 h1.2.1

/-- Use the validity of the actual input state when it was prepared by the
cast branch before handing the move to the priority loop. -/
theorem fcAct_ok2 (ctr cpy dest legal X) (ap : Nat) (R' : Rules) tg' (m : CMove) (cc : CC) (s2 : FC)
    (he : s2.cc = fcAct R' ctr cpy dest tg' legal X ap m cc) (hi : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) : FCOK s2 := by
  unfold FCOK
  rw [he]
  exact fcAct_ok R' ctr cpy dest tg' legal X ap m cc hi h6

/-- fcstep_ok, step-advance half (split off R16: the whole tree went over 8M heartbeats) -/
theorem fcstep_ok_done (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCOK s)
    (hd : s.cc.c.ps.stepDone = true) : FCOK (fcstep R ctr cpy dest tgt legal X a s i) := by
  unfold fcstep; dsimp only
  rw [if_pos hd]
  split
  · exact discStep_ok R ctr cpy dest tgt legal X s i h
  · let pos := pnext R a (fsOf s)
    let queued := withXqT (pnextQ R a (fsOf s)).2 R.table.n pos (fsOf s)
    let cleared := { queued with g := ReplGame.clrSk queued.g }
    let start := setGame cleared.g s.cc.c
    have hq := setGame_inv queued.g s.cc.c h.1 rfl rfl rfl
    have hv : Valid₆ (setGame queued.g s.cc.c).ps.s :=
      v6_of_back s.cc.c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h.2.1
    have start_eq : start.ps.s = cleared := rfl
    have t := thenW_ok R (skipX R s X) pos (thenSrc queued.g) start hq hv
    have e := entW_ok R (skipX R s X) pos _ t.1 t.2
    have eWin : let w := entW R (skipX R s X) pos (thenW R (skipX R s X) pos (thenSrc queued.g) cleared)
        Valid12 w.g ∧ WinOK w ∧ TokensOnBf w.g ∧ Valid₆ w := by
      have ⟨ei, ev⟩ := e
      simp only [GameValidStack.Inv] at ei
      dsimp only at ei ev ⊢
      rw [start_eq] at ei ev
      exact ⟨ei.1, ei.2.1, ei.2.2, ev⟩
    have e' : Inv { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c } ∧
        Valid₆ ({ s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c } : CS).ps.s := by
      unfold advStepX; dsimp only
      by_cases hk : skipsAt R a (fsOf s) = true
      · simp only [hk, ite_true]; exact ⟨hq, hv⟩
      · simp only [hk, Bool.false_eq_true, ite_false, GameValidStack.Inv]
        exact ⟨⟨eWin.1, eWin.2.1, eWin.2.2.1⟩, eWin.2.2.2⟩
    have e2 := settleC_ok R _ e'.1 e'.2
    exact ⟨e2.1, e2.2, prune_ok _⟩

/-- item 0 (R32): the generic special-action input on its own (keeps fcstep_ok_in under the heartbeat limit) -/
theorem fcstep_ok_gsa (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (h : FCOK s)
    (hd : ¬ s.cc.c.ps.stepDone = true) : FCOK (fcstep R ctr cpy dest tgt legal X a s (.sa pl k)) := by
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · have l := specialActionApply_ok (R.sa k) s.pos s.cc.c pl h.1 h.2.1
    have r := fcRound_ok R ctr cpy dest tgt legal X s.pos.active s.cc
      { s.cc with c := specialActionApply (R.sa k) s.pos s.cc.c pl } l.1 l.2
    exact ⟨r.1, r.2, by unfold fcRound; exact cmove_combat R ctr cpy dest tgt legal X _ _⟩
  · exact h

/-- fcstep_ok for the exile-from-hand special action (R34: split out of fcstep_ok_in, slowcheck) -/
theorem fcstep_ok_esa (R ctr cpy dest tgt legal X a) (s : FC) (pl j k : Nat) (h : FCOK s)
    (hd : ¬ s.cc.c.ps.stepDone = true) : FCOK (fcstep R ctr cpy dest tgt legal X a s (.exileSA pl j k)) := by
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · rename_i oa _
    split
    · have l0 := saC_ok (saPaid s.cc.c pl oa.2.1) j oa.1.owner oa.2 h.1 h.2.1
      have l := saK_ok (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g j oa.1.owner oa.2) (saPaid s.cc.c pl oa.2.1) l0.1 l0.2
      have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
        { s.cc with c := setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g j oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } l.1 l.2
      exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
    · exact h
  · exact h

/-- fcstep_ok, player-input half -/
theorem fcstep_ok_in (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCOK s)
    (hd : ¬ s.cc.c.ps.stepDone = true) : FCOK (fcstep R ctr cpy dest tgt legal X a s i) := by
  by_cases hi : ∃ pl k, i = .sa pl k
  · obtain ⟨pl, k, rfl⟩ := hi; exact fcstep_ok_gsa R ctr cpy dest tgt legal X a s pl k h hd
  by_cases hi2 : ∃ pl j k, i = .exileSA pl j k
  · obtain ⟨pl, j, k, rfl⟩ := hi2; exact fcstep_ok_esa R ctr cpy dest tgt legal X a s pl j k h hd
  have hcm := fcAct_fcok ctr cpy dest legal X s.pos.active s h
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · split
    · exact h
    · rename_i mv tg _
      have h1 : FCOK (preAct s (actTg (tgtC s tgt) tg) mv) := by
        unfold preAct; split
        · exact ⟨h.1, h.2.1, h.2.2⟩
        · exact h
      exact fcAct_fcok ctr cpy dest legal X s.pos.active _ h1 _ _ _
  · split; exact hcm _ _ _; exact h
  · split; exact hcm _ _ _; exact h
  · split; exact hcm _ _ _; exact h
  · rename_i j
    split
    · have l := landC_ok R s.cc.c (landActor R s j) j h.1 h.2.1
      have resolved := trigC_ok R.abil R.tmore R.tonce s.cc.c.ps.s.g
        { s.cc with c := landC R s.cc.c (landActor R s j) j } l.1 l.2
      have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
        (landReady R s.cc (landActor R s j) j) resolved.1 resolved.2
      exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
    · exact h
  · split; exact hcm _ _ _; exact h
  · exact h
  · rename_i pl
    have l := concedeC_ok s.cc.c pl h.1 h.2.1
    have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
      { s.cc with c := setGame (concedeG s.cc.c.ps.s.g pl) s.cc.c } l.1 l.2
    exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
  · rename_i pl rk tc ch
    have l := ordC_ok s.cc.c pl rk ch h.1 h.2.1
    have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
      { s.cc with c := setTch (setGame (setOrd s.cc.c.ps.s.g pl rk ch) s.cc.c) pl tc } l.1 l.2
    exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
  · split
    · exact h
    · split
      · rename_i o _ _
        split
        · split
          · exact h
          · rename_i result success
            exact fcCastAct_ok _ _ _ _ _ _ _ _ _ _ _ _ _ result success
              (fdIn_ok _ _ _ o.p.name s.cc.c _ _ _ _ _ _ h.1 h.2.1).1
              (fdIn_ok _ _ _ o.p.name s.cc.c _ _ _ _ _ _ h.1 h.2.1).2
        · exact h
      · exact h
  · exact hcm _ _ _
  · rename_i pl j
    split
    · have l := upReady_ok R s.cc pl j h.1 h.2.1
      have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
        (upReady R s.cc pl j) l.1 l.2
      exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
    · exact h
  · exfalso; exact hi2 ⟨_, _, _, rfl⟩
  · exfalso; exact hi ⟨_, _, rfl⟩

theorem fcstep_ok (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCOK s) :
    FCOK (fcstep R ctr cpy dest tgt legal X a s i) :=
  if hd : s.cc.c.ps.stepDone = true then fcstep_ok_done R ctr cpy dest tgt legal X a s i h hd
  else fcstep_ok_in R ctr cpy dest tgt legal X a s i h hd

end CR.GameValidAll

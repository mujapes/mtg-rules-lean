import CR.CastFrom
import CR.CastKw
import CR.Commander
import CR.GameCards
import CR.PlayerCtrGame
import CR.ReplGame
/-!
# 118 non-mana costs, paid all-or-nothing

* 118.3 a cost can't be paid without the resources to pay it FULLY (no partial payment)
* 119.4 paying N > 0 life needs life >= N; 119.4b paying 0 life is always possible
* 118.3 example: a tapped permanent can't be tapped to pay a cost
* each action uses the general moves (400.7 new objects, events): discard (GameCards),
  sacrifice/exile (GameMove), tap (GameTap)
-/
namespace CR.Gm
open CR
open CR.Cmd (findIn toStackFrom)

inductive CAct where
  | discard (card : Nat)          -- a specific card from hand
  | discardMatching (card : Nat) (quality : GO → Bool) -- discard a card of a specified quality
  | sac (perm : Nat)              -- 701.21
  | exileGy (card : Nat)          -- a card from your graveyard (escape)
  | tapP (perm : Nat)             -- {T}-like: tap an untapped permanent you control
  | life (n : Nat)                -- 119.4
  | tapS (perm : Nat)             -- 107.5 {T} in an activation cost: tap THIS permanent (302.6 for creatures)
  | untapS (perm : Nat)           -- 107.6 {Q}: untap this permanent (302.6 for creatures)
  | pctr (k n : Nat)              -- 107.14 {E} / 107.17a tickets: remove n counters of kind k from yourself

def lifeOf (g : Game) (pl : Nat) : Int := lifeV g pl   -- 810.9a/810.9b (R106): the team total in a shared-team game

def inZ (g : Game) (z : Zone) (pl i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.zone == z && holderOf o == pl

/-- 107.5/107.6 + 302.6: a creature's {T}/{Q} ability needs continuous control since its
controller's most recent turn began (`sick` clear) or haste (702.10); non-creatures always may -/
def symOK (o : GO) : Bool := !o.p.isCreature || !o.p.has SB.Flag.sick || o.p.has SB.Flag.haste

/-- Use the same replacement choice for checking and paying a discard cost. -/
def discardActionEvent (g : Game) (id : Nat) : ReplGame.CostEvent :=
  let g := { g with tshare := false }
  if (ReplGame.discardMadness g id).isSome then ReplGame.discardCostEvent g id
  else ReplGame.costEvent g (.move id .hand .graveyard {})

/-- 701.9c: a replacement that puts the discard into a hidden zone
without a reveal invalidates a cost that asks for the card's qualities. -/
def qualifiedDiscardOK (g : Game) (player id : Nat) (quality : GO → Bool) : Bool :=
  (g.objs.find? (fun o => o.p.id == id && isZ .hand player o)).any fun o =>
    -- Sharing life has no bearing on replacement choices for moving a card.
    quality o && match discardActionEvent g id with
      | .prohibited => false
      | .replaced => true
      | .happens (.move card .hand destination _) =>
        card == id && (publicZ destination ||
          ReplGame.hiddenDiscardReveal { g with tshare := false } id == some destination) &&
          destination != .stack && GameValid.canMoveCard destination o
      | .happens _ => false

/-- can this one action be paid right now? (118.3) -/
def canPay (g : Game) (pl : Nat) : CAct → Bool
  | .discard i => inZ g .hand pl i &&
      match discardActionEvent g i with
      | .prohibited => false
      | _ => true
  | .discardMatching i quality => qualifiedDiscardOK g pl i quality
  | .sac i => inZ g .battlefield pl i
  | .exileGy i => inZ g .graveyard pl i
  | .tapP i => g.objs.any fun o => o.p.id == i && onBf o && o.p.ctrl == pl && !o.p.tapped
  | .life n => n == 0 || (decide ((n : Int) ≤ lifeOf g pl) &&
      !ReplGame.costProhibited g (.prim pl (.life pl (-(n : Int)))))   -- 119.4b: zero can always be paid
  | .tapS i => g.objs.any fun o => o.p.id == i && onBf o && o.p.ctrl == pl && !o.p.tapped && symOK o
  | .untapS i => g.objs.any fun o => o.p.id == i && onBf o && o.p.ctrl == pl && o.p.tapped && symOK o
  | .pctr k n => decide (n ≤ g.pctr pl k)

/-- Resolve a permitted life payment and retain the replacement write-back for later costs. -/
def doPayLife (g : Game) (pl n : Nat) : Game :=
  if n = 0 then g else
    let d := -(n : Int)
    let event := ReplOne.REv.prim pl (.life pl d)
    let after := ReplGame.wbG (ReplGame.traceG g event) g
    match ReplGame.costEvent g event with
    | .prohibited => g
    | .replaced => after
    | .happens out =>
      let change := match out with
        | .prim _ (.life who amount) => if who = pl then amount else d
        | _ => d
      if change = 0 then after
      else { setLife after pl change with evs := after.evs ++ [.lifeChg pl change] }

/-- An ordinary cancellation pays the life part and writes back the replacement state. -/
theorem doPayLife_replaced (g : Game) (pl n : Nat) (hn : n ≠ 0)
    (h : ReplGame.costEvent g (.prim pl (.life pl (-(n : Int)))) = .replaced) :
    doPayLife g pl n = ReplGame.wbG (ReplGame.traceG g (.prim pl (.life pl (-(n : Int))))) g := by
  simp [doPayLife, hn, h]

def doPay (g : Game) (pl : Nat) : CAct → Game
  | .discard i | .discardMatching i _ =>
    (ReplGame.replT (ReplGame.registeredDiscard pl i)).run g
  | .sac i => sacrifice g pl i
  | .exileGy i => moveFirst (fun o => o.p.id == i && isZ .graveyard pl o) .exile g
  | .tapP i => setTap g i true
  | .life n => doPayLife g pl n
  | .tapS i => setTap g i true
  | .untapS i => setTap g i false
  | .pctr k n => (payPC g pl k n).getD g

/-- pay a list in order, each checked when it comes up; any failure = none (whole payment void) -/
def payAll (g : Game) (pl : Nat) : List CAct → Option Game
  | [] => some g
  | a :: as => if canPay g pl a then payAll (doPay g pl a) pl as else none

/-! ## Theorems -/

/-- 119.4: you can't pay more life than you have -/
theorem life_needs_total (g : Game) (pl n : Nat) (hn : 0 < n) (h : lifeOf g pl < n) : canPay g pl (.life n) = false := by
  have hn0 : n ≠ 0 := by omega
  have hle : ¬ ((n : Int) ≤ lifeOf g pl) := by omega
  simp [canPay, hn0, hle]

/-- A positive life cost blocked by a prohibition makes the whole payment fail. -/
theorem payAll_life_prohibited (g : Game) (pl n : Nat) (rest : List CAct)
    (hn : 0 < n) (hp : ReplGame.costProhibited g (.prim pl (.life pl (-(n : Int)))) = true) :
    payAll g pl (.life n :: rest) = none := by
  have hn0 : n ≠ 0 := by omega
  simp [payAll, canPay, hn0, hp]

/-- 118.3: a tapped permanent can't pay a tap cost -/
theorem tapped_cant_pay (g : Game) (pl i : Nat) (h : ∀ o ∈ g.objs, o.p.id = i → o.p.tapped = true) :
    canPay g pl (.tapP i) = false := by
  simp only [canPay, List.any_eq_false]; intro o ho; have := h o ho; by_cases hi : o.p.id = i <;> simp_all

/-- 118.3: if the first action can't be paid, nothing is paid -/
theorem payAll_first_fails (g : Game) (pl : Nat) (a : CAct) (as : List CAct) (h : canPay g pl a = false) :
    payAll g pl (a :: as) = none := by simp [payAll, h]

theorem payAll_nil (g : Game) (pl : Nat) : payAll g pl [] = some g := rfl

/-! ## castFrom with additional action costs (601.2f-h): card goes to the stack first (601.2a),
then mana AND the chosen actions are paid; any failure reverts the whole cast (734) -/

/-- `req z n acts`: the player's chosen actions are what this zone's keyword demands
(e.g. retrace: one discard of a land card). -/
def castFromA (perm : Zone → Nat → Option Cost) (req : Zone → Nat → List CAct → Bool) (sorc : Nat → Bool) (m : Bool)
    (c : CS) (z : Zone) (pl i : Nat) (acts : List CAct) : CS :=
  if seatAllowed c.ps.s.g c.ps.holder pl = false then c else
  match findIn c.ps.s.g z pl i with
  | none => c
  | some o =>
    if !req z o.p.name acts then c else
    match perm z o.p.name with
    | none => c
    | some k =>
      if !mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty then c else
      match payS c pl k with
      | none => c
      | some p' =>
        match payAll (toStackFrom c.ps.s.g o) pl acts with
        | none => c                                           -- 727: whole cast reverts
        | some g2 =>
          let s0 := c.ps.s
          let recorded := recordCastColors s0.g (castPaymentColors s0.g (c.pools.getD pl {}) p') g2
          let s1 : WG := { s0 with g := recorded, stack := (s0.g.fresh, 0) :: s0.stack }
          { ps := { c.ps with s := s1, passes := 0 }, pools := c.pools.set pl p', snow := snowAfter c pl k.snowS }

/-- The action-cost casting model adds a stack entry exactly when every
check and both kinds of payment succeed. -/
theorem castFromA_pushes_iff (perm req sorc main) (c : CS) (z : Zone)
    (pl i : Nat) (acts : List CAct) :
    (castFromA perm req sorc main c z pl i acts).ps.s.stack.length = c.ps.s.stack.length + 1 ↔
    seatAllowed c.ps.s.g c.ps.holder pl = true ∧
    ∃ (spell : GO) (cost : Cost) (pool : Mana) (after : Game),
      findIn c.ps.s.g z pl i = some spell ∧ req z spell.p.name acts = true ∧
      perm z spell.p.name = some cost ∧
      mayCast (sorc spell.p.name) main (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true ∧
      payS c pl cost = some pool ∧ payAll (toStackFrom c.ps.s.g spell) pl acts = some after := by
  cases seat : seatAllowed c.ps.s.g c.ps.holder pl with
  | false => simp [castFromA, seat]
  | true =>
    cases found : findIn c.ps.s.g z pl i with
    | none => simp [castFromA, seat, found]
    | some spell =>
      cases required : req z spell.p.name acts with
      | false => simp [castFromA, seat, found, required]
      | true =>
        cases permitted : perm z spell.p.name with
        | none => simp [castFromA, seat, found, required, permitted]
        | some cost =>
          cases timing : mayCast (sorc spell.p.name) main (seatAllowed c.ps.s.g c.ps.active pl)
              c.ps.s.stack.isEmpty with
          | false => simp [castFromA, seat, found, required, permitted, timing]
          | true =>
            cases mana : payS c pl cost with
            | none => simp [castFromA, seat, found, required, permitted, timing, mana]
            | some pool =>
              cases payment : payAll (toStackFrom c.ps.s.g spell) pl acts <;>
                simp [castFromA, seat, found, required, permitted, timing, mana, payment]

/-- A failed action payment rolls back a cast regardless of whether the
seat, permission, timing, and mana checks succeed. -/
theorem castFromA_payment_failed (perm req sorc main) (c : CS) (z : Zone)
    (pl i : Nat) (acts : List CAct) (spell : GO)
    (found : findIn c.ps.s.g z pl i = some spell)
    (failed : payAll (toStackFrom c.ps.s.g spell) pl acts = none) :
    castFromA perm req sorc main c z pl i acts = c := by
  simp only [castFromA, found]
  split
  · rfl
  · split
    · rfl
    · cases permission : perm z spell.p.name with
      | none => simp [permission]
      | some cost =>
        simp only [permission]
        split
        · rfl
        · cases payment : payS c pl cost <;> simp [payment, failed]

/-- 727: if the action costs can't all be paid, nothing at all happens (mana not spent either) -/
theorem castFromA_unpaid (perm req sorc m) (c : CS) (z : Zone) (pl i : Nat) (acts : List CAct) (o : GO) (k : Cost) (p' : Mana)
    (hh : c.ps.holder = pl) (hf : findIn c.ps.s.g z pl i = some o) (hr : req z o.p.name acts = true)
    (hp : perm z o.p.name = some k) (ht : mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hm : payS c pl k = some p') (ha : payAll (toStackFrom c.ps.s.g o) pl acts = none) :
    castFromA perm req sorc m c z pl i acts = c := by
  simp only [castFromA, hh, seatAllowed_self, Bool.true_eq_false, ite_false, hf, hr, hp, ht, Bool.not_true, Bool.false_eq_true]
  rw [hm]; simp only [ha]

/-- A characteristic-qualified discard redirected without a reveal to a
hidden zone fails before anything can pay the rest of the cost. -/
theorem qualified_discard_hidden (g : Game) (player id : Nat) (quality : GO → Bool)
    (destination : Zone) (entry : ReplOne.EntM)
    (hidden : publicZ destination = false)
    (noReveal : ReplGame.hiddenDiscardReveal { g with tshare := false } id = none)
    (redirected : discardActionEvent g id =
      .happens (.move id .hand destination entry)) (rest : List CAct) :
    payAll g player (.discardMatching id quality :: rest) = none := by
  simp only [payAll, canPay, qualifiedDiscardOK, redirected, hidden, noReveal, Bool.and_false, Bool.false_and, Bool.false_or, reduceCtorEq]
  cases g.objs.find? (fun o => o.p.id == id && isZ .hand player o) <;> simp

/-- A public reveal makes the chosen card's characteristics usable as a
qualified discard cost even when the replacement puts it in a hidden zone. -/
theorem qualified_discard_revealed (g : Game) (player id : Nat) (quality : GO → Bool) (card : GO)
    (destination : Zone) (entry : ReplOne.EntM) (rest : List CAct)
    (chosen : g.objs.find? (fun o => o.p.id == id && isZ .hand player o) = some card)
    (matching : quality card = true)
    (redirected : discardActionEvent g id = .happens (.move id .hand destination entry))
    (revealed : ReplGame.hiddenDiscardReveal { g with tshare := false } id = some destination)
    (legal : destination ≠ .stack ∧ GameValid.canMoveCard destination card = true) :
    payAll g player (.discardMatching id quality :: rest) =
      payAll (doPay g player (.discardMatching id quality)) player rest := by
  simp [payAll, canPay, qualifiedDiscardOK, chosen, matching, redirected, revealed, legal.1, legal.2]

#guard
  let card : SB.Perm :=
    { id := 1, ctrl := 0, name := 1, tough := 0, damage := 0, dt := false,
      legend := false, kwp := [(260, 0)] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [{ zone := .hand, p := card }], pls := [player], fresh := 2,
      kwT := [{ flag := 260, zone := .exile, pat := fun _ _ _ _ => none }],
      ext := fun tag => if tag = Mad.madnessFlagsTag then [[260, 0]] else [] }
  let ext tag := if tag = ReplGame.rTag then [[-1, 0, 6, 1, 1, 5, 11, 0, 0, -1, 1]] else g.ext tag
  let blocked := { g with ext := ext }
  let exilesFor (cost : CAct) := (payAll g 0 [cost]).any fun after =>
    (objById after 2).any (fun o => o.zone == .exile) &&
      after.evs.contains (Mad.madnessExiledEvent 2 260 0)
  exilesFor (.discard 1) && exilesFor (.discardMatching 1 (fun _ => true)) &&
    (payAll blocked 0 [.discard 1]).isNone &&
    (payAll g 0 [.discard 1, .life 21]).isNone

#guard
  let card : SB.Perm :=
    { id := 1, ctrl := 0, name := 1, tough := 0, damage := 0, dt := false, legend := false }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let board : Game := { objs := [{ zone := .hand, p := card }], pls := [player], fresh := 2 }
  let replace (action : Nat) :=
    { board with ext := fun tag =>
      if tag = ReplGame.rTag then [[-1, 0, 6, 1, 1, 3, Int.ofNat action, 0, 0, -1, 1]]
      else board.ext tag }
  let cost : CAct := .discardMatching 1 (fun _ => true)
  let revealed := replace ReplGame.revealRedirectAct
  (payAll (replace 2) 0 [cost]).isNone &&
    (payAll revealed 0 [cost]).any (fun after =>
      (objById after 2).any (fun o => o.zone == .library) &&
        after.rvl.contains (2, none) && (after.ext ReplGame.rTag).isEmpty) &&
    (payAll revealed 0 [cost, .life 21]).isNone

/-- no action costs: exactly the general cast (castFrom) -/
theorem castFromA_plain (perm sorc m) (c : CS) (z : Zone) (pl i : Nat) :
    castFromA perm (fun _ _ acts => acts.isEmpty) sorc m c z pl i [] = castFrom perm sorc m c z pl i := by
  unfold castFromA castFrom; split
  · rfl
  · cases hf : findIn c.ps.s.g z pl i with
    | none => rfl
    | some o =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
      cases hp : perm z o.p.name with
      | none => rfl
      | some k =>
        simp only
        split
        · rfl
        · cases hm : payS c pl k <;> simp [payAll]

/-- 702.81a retrace's demand: exactly one discard, of a land card -/
def retraceReq (isLand : Nat → Bool) (g : Game) : List CAct → Bool
  | [.discard j] => g.objs.any fun o => o.p.id == j && isLand o.p.name
  | _ => false

/-- Retrace pays its land discard through the characteristic-qualified
action cost, after the spell moves to the stack. -/
def castRetrace (hasRetrace isLand : Nat → Bool) (mana : Nat → Cost) (sorc : Nat → Bool)
    (main : Bool) (c : CS) (pl source payment : Nat) : CS :=
  let permitted := fun (zone : Zone) name =>
    if zone == .graveyard && hasRetrace name then some (mana name) else none
  castFromA permitted (fun _ _ _ => true) sorc main c .graveyard pl source
    [.discardMatching payment (fun card => isLand card.p.name)]

/-- The retrace payment checks visibility and characteristics on the
announced spell's game. Failure rolls back the spell move and mana payment. -/
theorem castRetrace_bad_discard (hasRetrace isLand : Nat → Bool) (mana : Nat → Cost)
    (sorc : Nat → Bool) (main : Bool) (c : CS) (pl source payment : Nat) (spell : GO)
    (found : findIn c.ps.s.g .graveyard pl source = some spell)
    (unpayable : qualifiedDiscardOK (toStackFrom c.ps.s.g spell) pl payment
      (fun card => isLand card.p.name) = false) :
    castRetrace hasRetrace isLand mana sorc main c pl source payment = c := by
  unfold castRetrace
  apply castFromA_payment_failed _ _ _ _ _ _ _ _ _ spell found
  simp [payAll, canPay, unpayable]

/-- After a legal announcement and payment, retrace leaves the spell on the
stack and commits the state produced by the discard, including its events. -/
theorem castRetrace_paid (hasRetrace isLand : Nat → Bool) (mana : Nat → Cost)
    (sorc : Nat → Bool) (main : Bool) (c : CS) (pl source payment : Nat)
    (spell : GO) (pool : Mana) (after : Game)
    (seat : seatAllowed c.ps.s.g c.ps.holder pl = true)
    (found : findIn c.ps.s.g .graveyard pl source = some spell)
    (granted : hasRetrace spell.p.name = true)
    (timing : mayCast (sorc spell.p.name) main (seatAllowed c.ps.s.g c.ps.active pl)
      c.ps.s.stack.isEmpty = true)
    (paidMana : payS c pl (mana spell.p.name) = some pool)
    (paidDiscard : payAll (toStackFrom c.ps.s.g spell) pl
      [.discardMatching payment (fun card => isLand card.p.name)] = some after) :
    castRetrace hasRetrace isLand mana sorc main c pl source payment =
      { ps := { c.ps with
          s := { c.ps.s with
            g := recordCastColors c.ps.s.g (castPaymentColors c.ps.s.g (c.pools.getD pl {}) pool) after
            stack := (c.ps.s.g.fresh, 0) :: c.ps.s.stack }
          passes := 0 }
        pools := c.pools.set pl pool
        snow := snowAfter c pl (mana spell.p.name).snowS } := by
  simp [castRetrace, castFromA, seat, found, granted, timing, paidMana, paidDiscard]

/-- 702.133a jump-start: discard exactly one card (any card) -/
def jumpStartReq : List CAct → Bool
  | [.discard _] => true
  | _ => false

/-- Jump-start pays the selected hand card in the same transaction as
announcing the spell and paying its mana cost. The leave-stack replacement
is a separate part of the keyword. -/
def castJumpStart (hasJumpStart : Nat → Bool) (mana : Nat → Cost) (sorc : Nat → Bool)
    (main : Bool) (c : CS) (pl source payment : Nat) : CS :=
  let permitted := fun (zone : Zone) name =>
    if zone == .graveyard && hasJumpStart name then some (mana name) else none
  castFromA permitted (fun _ _ => jumpStartReq) sorc main c .graveyard pl source
    [.discard payment]

theorem castJumpStart_bad_discard (hasJumpStart : Nat → Bool) (mana : Nat → Cost)
    (sorc : Nat → Bool) (main : Bool) (c : CS) (pl source payment : Nat) (spell : GO)
    (found : findIn c.ps.s.g .graveyard pl source = some spell)
    (unpayable : canPay (toStackFrom c.ps.s.g spell) pl (.discard payment) = false) :
    castJumpStart hasJumpStart mana sorc main c pl source payment = c := by
  unfold castJumpStart
  apply castFromA_payment_failed _ _ _ _ _ _ _ _ _ spell found
  simp [payAll, unpayable]

/-- A paid jump-start commits the selected discard's state and events along
with the spell and its mana payment. -/
theorem castJumpStart_paid (hasJumpStart : Nat → Bool) (mana : Nat → Cost)
    (sorc : Nat → Bool) (main : Bool) (c : CS) (pl source payment : Nat)
    (spell : GO) (pool : Mana) (after : Game)
    (seat : seatAllowed c.ps.s.g c.ps.holder pl = true)
    (found : findIn c.ps.s.g .graveyard pl source = some spell)
    (granted : hasJumpStart spell.p.name = true)
    (timing : mayCast (sorc spell.p.name) main (seatAllowed c.ps.s.g c.ps.active pl)
      c.ps.s.stack.isEmpty = true)
    (paidMana : payS c pl (mana spell.p.name) = some pool)
    (paidDiscard : payAll (toStackFrom c.ps.s.g spell) pl [.discard payment] = some after) :
    castJumpStart hasJumpStart mana sorc main c pl source payment =
      { ps := { c.ps with
          s := { c.ps.s with
            g := recordCastColors c.ps.s.g (castPaymentColors c.ps.s.g (c.pools.getD pl {}) pool) after
            stack := (c.ps.s.g.fresh, 0) :: c.ps.s.stack }
          passes := 0 }
        pools := c.pools.set pl pool
        snow := snowAfter c pl (mana spell.p.name).snowS } := by
  simp [castJumpStart, castFromA, jumpStartReq, seat, found, granted, timing, paidMana, paidDiscard]

/-- 702.138a escape: exile exactly `n` OTHER cards from your graveyard (distinct, not the card itself) -/
def escapeReq (self n : Nat) (acts : List CAct) : Bool :=
  acts.length == n &&
  acts.all (fun a => match a with | .exileGy j => j != self | _ => false) &&
  ((acts.filterMap fun a => match a with | .exileGy j => some j | _ => none).eraseDups.length == n)

theorem escape_not_self (self n : Nat) (acts : List CAct) (h : escapeReq self n acts = true) :
    ∀ a ∈ acts, a ≠ .exileGy self := by
  intro a ha he; subst he
  simp only [escapeReq, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 _ ha; simp at this

theorem escape_count (self n : Nat) (acts : List CAct) (h : escapeReq self n acts = true) : acts.length = n := by
  simp only [escapeReq, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

theorem jumpStart_one (acts : List CAct) (h : jumpStartReq acts = true) : acts.length = 1 := by
  unfold jumpStartReq at h; split at h <;> simp_all

end CR.Gm

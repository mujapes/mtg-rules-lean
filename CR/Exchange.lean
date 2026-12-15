import CR.ReplGame
/-!
# 701.12 exchange as ONE rule on values
* 701.12a all-or-nothing: if the entire exchange can't be done, none of it happens
* 701.12b control: same controller => nothing; else each gains the other's
* 701.12c/g life (and any number): each becomes the other's PREVIOUS value, as gain/loss events
`can` = whether every part can be done (e.g. both permanents still there, life change allowed).
-/
namespace CR.Exch

def swap {α} (f : Nat → α) (a b : Nat) : Nat → α :=
  fun x => if x = a then f b else if x = b then f a else f x

def exchange {α} (can : Bool) (f : Nat → α) (a b : Nat) : Nat → α := if can then swap f a b else f

theorem not_can {α} (f : Nat → α) (a b : Nat) : exchange false f a b = f := rfl

/-- each value becomes the other's previous value -/
theorem swap_a {α} (f : Nat → α) (a b : Nat) : swap f a b a = f b := by simp [swap]
theorem swap_b {α} (f : Nat → α) (a b : Nat) : swap f a b b = f a := by
  unfold swap; by_cases h : b = a <;> simp [h]

theorem swap_other {α} (f : Nat → α) (a b x : Nat) (ha : x ≠ a) (hb : x ≠ b) : swap f a b x = f x := by
  simp [swap, ha, hb]

/-- 701.12b: exchanging equal values (same controller / same life) changes nothing -/
theorem swap_same {α} (f : Nat → α) (a b : Nat) (h : f a = f b) : swap f a b = f := by
  funext x; unfold swap; split <;> (try split) <;> simp_all

/-- exchanging twice restores -/
theorem swap_swap {α} (f : Nat → α) (a b : Nat) : swap (swap f a b) a b = f := by
  funext x; unfold swap; by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : b = a <;> simp_all

/-- 701.12c life exchange as gain/loss amounts: delta for a = old b - old a -/
def lifeDelta (life : Nat → Int) (a b : Nat) : Int × Int := (life b - life a, life a - life b)

theorem lifeDelta_sum (life : Nat → Int) (a b : Nat) : (lifeDelta life a b).1 + (lifeDelta life a b).2 = 0 := by
  simp [lifeDelta]; omega
/-! ## 701.12d, f: exchanging cards in two card zones -/

open CR CR.Gm CR.GameValid

abbrev ZoneExchange := List (Nat × Zone × Zone)

private def exchangeZoneSupported : Zone → Bool
  | .hand | .library | .graveyard | .exile | .command => true
  | _ => false

private def exchangePlan (a b : Zone) (left right : List Nat) : ZoneExchange :=
  left.map (fun id => (id, a, b)) ++ right.map (fun id => (id, b, a))

private def exchangeableCard (o : GO) : Bool := !o.token && !o.copy && !o.emblem

private def exchangeMoves (player : Nat) (plan : ZoneExchange) : EffI :=
  plan.foldr (fun (id, source, destination) next =>
    .seq (.first (fun o => o.owner == player && o.p.id == id && o.zone == source &&
      exchangeableCard o) destination) next) (.prims 0 [])

private def movedAsPlanned (events : List Event) (move : Nat × Zone × Zone) : Bool :=
  events.any fun
    | .zone old _ source destination => old == move.1 && source == move.2.1 && destination == move.2.2
    | _ => false

/-- Check every move on an isolated game value, using the same replacement
step as resolution. A blocked or redirected move cancels the exchange. -/
def exchangeCardsOK (g : Game) (owner : Nat) (a b : Zone) (left right : List Nat) : Bool :=
  let plan := exchangePlan a b left right
  a != b && exchangeZoneSupported a && exchangeZoneSupported b &&
    decide ((left ++ right).Nodup) &&
    let preview := (ReplGame.replT (exchangeMoves owner plan)).run g
    plan.all (movedAsPlanned (preview.evs.drop g.evs.length))

def exchangeCards (owner : Nat) (a b : Zone) (left right : List Nat) : EffI :=
  .look (fun g => if exchangeCardsOK g owner a b left right then 1 else 0) fun allowed =>
    if allowed = 1 then exchangeMoves owner (exchangePlan a b left right) else .prims 0 []

private def zoneCards (g : Game) (owner : Nat) (zone : Zone) : List Nat :=
  (g.objs.filter (fun o => o.owner == owner && o.zone == zone && exchangeableCard o)).map (·.p.id)

def exchangeZones (owner : Nat) (a b : Zone) : EffI :=
  ReplGame.lookL (fun g => zoneCards g owner a) fun left =>
    ReplGame.lookL (fun g => zoneCards g owner b) (exchangeCards owner a b left)

theorem exchangeCards_blocked (g : Game) (owner : Nat) (a b : Zone) (left right : List Nat)
    (blocked : exchangeCardsOK g owner a b left right = false) :
    (exchangeCards owner a b left right).run g = g := by
  simp [exchangeCards, EffI.run, blocked, runPrims]

theorem exchangeZones_captures_both (g : Game) (owner : Nat) (a b : Zone) :
    (exchangeZones owner a b).run g =
      (exchangeCards owner a b (zoneCards g owner a) (zoneCards g owner b)).run g := by
  unfold exchangeZones
  rw [ReplGame.lookL_run, ReplGame.lookL_run]

private def attachedMoves (outgoing incoming : Nat) (zone : Zone) : EffI :=
  .seq (.leave outgoing zone) (.move incoming .battlefield)

private def attachment (o : GO) : Option Tgt :=
  (o.p.attached.map Tgt.obj).or (o.p.attachedPl.map Tgt.pl)

private def attachTo (fresh : Nat) : Tgt → EffI
  | .obj host => .attach fresh host
  | .pl player => .attachP fresh player

private def attachedPlan (allowed : Game → GO → GO → Bool) (g : Game)
    (outgoing incoming : Nat) (zone : Zone) : List Nat :=
  if !exchangeZoneSupported zone || outgoing == incoming then [] else
    match findBf g outgoing, objById g incoming with
    | some attached, some replacement =>
      if replacement.zone != zone || !exchangeableCard attached ||
          !exchangeableCard replacement || !allowed g attached replacement then [] else
        match attachment attached with
        | none => []
        | some host =>
          let moves := (ReplGame.replT (attachedMoves outgoing incoming zone)).run g
          let events := moves.evs.drop g.evs.length
          if !movedAsPlanned events (outgoing, .battlefield, zone) then [] else
            let next := events.findSome? fun
              | .zone old fresh source .battlefield =>
                if old == incoming && source == zone then some fresh else none
              | _ => none
            match next with
            | none => []
            | some fresh =>
              let preview := (ReplGame.replT (attachTo fresh host)).run moves
              if (findBf preview fresh).any (fun o => attachment o == some host) then
                match host with
                | .obj id => [fresh, id, 0]
                | .pl player => [fresh, player, 1]
              else []
    | _, _ => []

private def exchangeAttached (allowed : Game → GO → GO → Bool) (outgoing incoming : Nat)
    (zone : Zone) : EffI :=
  ReplGame.lookL (fun g => attachedPlan allowed g outgoing incoming zone) fun
    | [fresh, host, 0] => .seq (attachedMoves outgoing incoming zone) (.attach fresh host)
    | [fresh, player, 1] => .seq (attachedMoves outgoing incoming zone) (.attachP fresh player)
    | _ => .prims 0 []

private def ownedBy (owner : Nat) (_ : Game) (outgoing incoming : GO) : Bool :=
  outgoing.owner == owner && incoming.owner == owner

/-- 701.12e: exchange two cards of the same owner. The incoming card
takes over the existing attachment if both moves and the attachment succeed. -/
def exchangeAttachedCard (owner outgoing incoming : Nat) (zone : Zone) : EffI :=
  exchangeAttached (ownedBy owner) outgoing incoming zone

theorem exchangeAttachedCard_blocked (g : Game) (owner outgoing incoming : Nat) (zone : Zone)
    (blocked : attachedPlan (ownedBy owner) g outgoing incoming zone = []) :
    (exchangeAttachedCard owner outgoing incoming zone).run g = g := by
  unfold exchangeAttachedCard exchangeAttached
  rw [ReplGame.lookL_run, blocked]
  rfl

private def auraSwapAllowed (player : Nat) (g : Game) (outgoing incoming : GO) : Bool :=
  outgoing.p.aura && incoming.p.aura && ownedBy player g outgoing incoming

/-- The ability's controller may decline or choose an Aura in their hand.
Both cards must be owned by the ability’s controller. -/
def auraSwap (player outgoing : Nat) (incoming : Option Nat) : EffI :=
  match incoming with
  | none => .prims 0 []
  | some card => exchangeAttached (auraSwapAllowed player) outgoing card .hand

/-- Aura swap has the normal activated-ability timing and mana payment. -/
def auraSwapAb (mana : Cost) : Ab := { mana := mana }

def auraSwapChoice (player outgoing choice : Nat) : EffI :=
  .look (fun g => g.picks (player, choice)) fun
    | 0 => auraSwap player outgoing none
    | card + 1 => auraSwap player outgoing (some card)

theorem auraSwap_declined (g : Game) (player outgoing : Nat) :
    (auraSwap player outgoing none).run g = g := rfl

theorem auraSwap_blocked (g : Game) (player outgoing incoming : Nat)
    (blocked : attachedPlan (auraSwapAllowed player) g outgoing incoming .hand = []) :
    (auraSwap player outgoing (some incoming)).run g = g := by
  unfold auraSwap exchangeAttached
  rw [ReplGame.lookL_run, blocked]
  rfl

end CR.Exch

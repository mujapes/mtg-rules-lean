import CR.KwVisitLoop
import CR.Airbend
/-!
# Three new events on the loop: roll (706/701.52), gift (702.174c), airbend (701.65b) (R31)

R31: `Event.roll pl s r k` (player pl rolled an s-sided die, natural result r; k = 1: a roll to
visit, 701.52a), `Event.gift pl opp` (pl gives a gift to opp, 702.174c), `Event.airbend pl` (pl
airbent one or more objects, 701.65b). Effects emit them through bookkeeping (EffI.book may append
events), the loop collects triggers on every event of the move (GameValidAllP2.trigC), so triggered
abilities on them are ordinary trigger patterns (GPat = GO → Event → Bool) in Rules.abil.
* rollEv / rollEv_run: a die roll through the random input that also logs its event
* visitPat / visit_fires: 702.159a the visit ability is a TRIGGERED ability of each Attraction:
  it triggers on its controller's roll to visit iff the result is lit (closes the GAPS 339 shortcut:
  KwVisitLoop.visitE ran the effects directly)
* visitPat_other_roll: an ordinary roll (k ≠ 1) does not trigger it
* giftE / gift_logged / giftPat: 702.174c "whenever you give a gift" triggers on the gift event
* airbendSE / airbend_logged: 701.65b "whenever a player airbends" triggers on the airbend event,
  once per instruction however many objects (one event)
-/
namespace CR.KwEventsLoop
open CR CR.Gm CR.GameValid CR.RandomLoop CR.KwVisitLoop CR.Airbend

/-- log one event (bookkeeping) -/
def logE (e : Event) : EffI := .book (fun g => { g with evs := g.evs ++ [e] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem logE_run (e : Event) (g : Game) : (logE e).run g = { g with evs := g.evs ++ [e] } := rfl

/-- 706.2 + R31: pl rolls an s-sided die (kind k), the result is the next random input; the roll is logged -/
def rollEv (pl s k : Nat) (then_ : Nat → EffI) : EffI :=
  roll s (fun r => .seq (logE (.roll pl s r k)) (then_ r))

/-- 706.7: all die kinds, including the planar die, satisfy a generic roll trigger. -/
def rollPat (whose : GO → Nat → Bool) : GPat := fun source event =>
  match event with
  | .roll roller _ _ _ => whose source roller
  | _ => false

/-- 706.7: numeric comparisons can read numbered dice, including visit dice. -/
def numericRoll (event : Event) : Option Nat :=
  match event with
  | .roll _ _ face kind => if kind = 2 then none else some face
  | _ => none

theorem planar_roll_pattern (whose : GO → Nat → Bool) (source : GO) (player face : Nat) :
    rollPat whose source (.roll player 6 face 2) = whose source player ∧
    numericRoll (.roll player 6 face 2) = none := ⟨rfl, rfl⟩

/-- 701.52a: rolling to visit = a six-sided roll of kind 1 -/
def visitRoll (pl : Nat) (then_ : Nat → EffI) : EffI := rollEv pl 6 1 then_

/-- 702.159a: an Attraction's visit ability triggers on its controller's roll to visit with a lit result -/
def visitPat (lit : GO → List Nat) : GPat := fun o e =>
  match e with
  | .roll pl s r k => onBf o && o.p.ctrl == pl && s == 6 && k == 1 && (lit o).contains r
  | _ => false

/-- THEOREM (702.159a): it triggers exactly for its controller's roll to visit with a lit result -/
theorem visit_fires (lit : GO → List Nat) (o : GO) (pl r : Nat) :
    visitPat lit o (.roll pl 6 r 1) = true ↔ onBf o = true ∧ o.p.ctrl = pl ∧ r ∈ lit o := by
  simp [visitPat, and_assoc]

/-- THEOREM (702.159a): a roll that is not a roll to visit never triggers it -/
theorem visitPat_other_roll (lit : GO → List Nat) (o : GO) (pl s r k : Nat) (hk : k ≠ 1) :
    visitPat lit o (.roll pl s r k) = false := by
  simp [visitPat, hk]

/-- 702.174c: pl gives a gift to opp (the gift's own effect is card data) -/
def giftE (pl opp : Nat) (gift : EffI) : EffI := .seq gift (logE (.gift pl opp))

/-- 702.174c: "whenever you give a gift" on a permanent controlled by pl -/
def giftPat : GPat := fun o e =>
  match e with
  | .gift pl _ => onBf o && o.p.ctrl == pl
  | _ => false

theorem gift_logged (pl opp : Nat) (gift : EffI) (g : Game) :
    ((giftE pl opp gift).run g).evs = (gift.run g).evs ++ [.gift pl opp] := rfl

theorem giftPat_fires (o : GO) (pl opp : Nat) : giftPat o (.gift pl opp) = true ↔ onBf o = true ∧ o.p.ctrl = pl := by
  simp [giftPat]

/-- 701.65a/b: pl airbends spells ts: the stack-side exile requests and ONE airbend event -/
def airbendSE (pl : Nat) (ts : List Nat) : EffI :=
  .seq (.book (fun g => { g with sxo := g.sxo ++ ts.map (fun t => (t, some two)) }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
       (logE (.airbend pl))

theorem airbend_logged (pl : Nat) (ts : List Nat) (g : Game) :
    ((airbendSE pl ts).run g).evs = g.evs ++ [.airbend pl] ∧
    ((airbendSE pl ts).run g).sxo = g.sxo ++ ts.map (fun t => (t, some two)) := ⟨rfl, rfl⟩

end CR.KwEventsLoop

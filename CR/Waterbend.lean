import CR.PaySub
import CR.ActEv
import CR.GameCastEv
import CR.GameValidStackP3
/-!
# 701.67 waterbend: a labelled payment substitute (GAPS 133)

701.67a "Waterbend [cost]": for each GENERIC mana in that cost you may tap an untapped artifact or
creature you control instead of paying it. 701.67b: when the waterbend cost is only part of the
total cost (601.2f totals it with everything else), the taps may pay only the generic mana that
came from the waterbend part. So the total cost keeps a label: `wgen` = the generic amount of the
waterbend component. The taps (`wb`, object ids) are generic-only substitutions run through the
one substitute rule (PaySub.subAll, shared with convoke/improvise/delve: every object once,
nothing paid that is not left in the cost), capped by `wgen`.
701.67c: "whenever a player waterbends" = whenever they pay a waterbend cost, however paid.
-/
namespace CR.Waterbend
open CR CR.Gm CR.GameValidStack

/-- the total cost with its waterbend component labelled (601.2f keeps the label) -/
structure WCost where
  total : Cost
  wgen  : Nat   -- generic mana that came from the waterbend cost
  hle   : wgen ≤ total.generic

/-- 701.67a/b: pay `t.total` using other substitutes `use` and waterbend taps `wb`
(`ok` = the tapped object is an untapped artifact or creature the payer controls) -/
def pay (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) : Option Cost :=
  if wb.length ≤ t.wgen && wb.all ok then subAll t.total (use ++ wb.map fun i => (i, none)) else none

/-- 701.67b: waterbend pays at most the waterbend cost's generic part, even when the total has
more generic mana -/
theorem pay_cap (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) : wb.length ≤ t.wgen := by
  unfold pay at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
  · cases h

/-- 701.67a: every tapped object is an allowed one -/
theorem pay_ok (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) : ∀ i ∈ wb, ok i = true := by
  unfold pay at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc; exact hc.2
  · cases h

/-- 701.67a + 601.2h: no object both convokes/improvises and waterbends, none taps twice -/
theorem pay_distinct (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) :
    ((use ++ wb.map fun i => ((i, none) : Nat × Option Nat)).map (·.1)).Nodup := by
  unfold pay at h; split at h
  · exact subAll_distinct _ _ _ h
  · cases h

/-- each tap pays exactly one mana: the cost left shrinks by one per substitution -/
theorem pay_size (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) :
    c.size + use.length + wb.length = t.total.size := by
  unfold pay at h; split at h
  · have := subAll_size _ _ _ h; simp at this; omega
  · cases h

/-- the waterbend component alone (701.67a): the label is the whole generic part -/
def alone (c : Cost) : WCost := ⟨c, c.generic, Nat.le_refl _⟩

/-- 701.67c: a waterbend trigger fires on paying the cost, whatever mix of mana and taps paid it -/
def waterbends (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) : Bool := (pay t ok use wb).isSome

theorem waterbends_any_mix (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) :
    waterbends t ok use wb = true := by simp [waterbends, h]

/-! ## Paying a waterbend cost in the game -/

/-- A waterbend tap uses the object's current characteristics and control.
It is not a tap-symbol cost and therefore does not read summoning sickness. -/
def canWaterbend (g : Game) (player id : Nat) : Bool :=
  (findBf g id).any fun o =>
    let now := UNow.uNow g.tbase g o id
    !o.p.tapped && now.ctrl == player &&
      (now.ty.cre || now.ty.ctype.testBit SB.CT.artifact) &&
      !ReplGame.costProhibited g (.tap id true)

/-- A successful cost produces a single event, including costs paid entirely
with mana and costs of zero. The payload counts payments, not taps. -/
def finishPayment (g : Game) (player : Nat) : Game := (ActEv.actEv 18 player 1).run g

private def payTaps (g : Game) (player : Nat) (taps : List Nat) : Option Game :=
  taps.foldlM (fun state id =>
    if canWaterbend state player id then some ((ReplGame.replT (.tap id true)).run state)
    else none) g

def payCost (c : CS) (player : Nat) (cost : WCost) (taps : List Nat) : Option CS := do
  let remainder ← pay cost (canWaterbend c.ps.s.g player) [] taps
  let pool ← payS c player remainder
  let tapped ← payTaps c.ps.s.g player taps
  return setGame (finishPayment tapped player)
    { c with pools := c.pools.set player pool, snow := snowAfter c player remainder.snowS }

/-- Cast using a labelled total cost and an explicit tap choice. Returning
the starting state on failure keeps the chosen permanents and mana unspent. -/
def castWaterbend (cost : Nat → WCost) (sorc : Nat → Bool) (main : Bool)
    (c : CS) (player card : Nat) (taps : List Nat) : CS :=
  match findCast c.ps.s.g player card with
  | none => c
  | some o =>
    if !ReplGame.castOK c.ps.s.g card o.zone then c else
      match pay (cost o.p.name) (canWaterbend c.ps.s.g player) [] taps with
      | none => c
      | some remainder =>
        let casted := Gm.cast (fun _ => remainder) sorc main c player card
        if casted.ps.s.g.fresh = c.ps.s.g.fresh then c else
          match payTaps casted.ps.s.g player taps with
          | none => c
          | some tapped =>
            let g := finishPayment tapped player
            let casts := completedSpellEvents c casted player
            setGame { g with evs := g.evs ++ casts ++ expenditureEvents casts c casted } casted

/-- Trigger pattern for “whenever you waterbend”. -/
def youWaterbend : GPat := fun o e =>
  match e with
  | .ext tag [18, player, 1] => tag == ActEv.evTag && player == (o.p.ctrl : Int)
  | _ => false

theorem finishPayment_event (g : Game) (player : Nat) :
    (finishPayment g player).evs = g.evs ++ [.ext ActEv.evTag [18, (player : Int), 1]] :=
  ActEv.actEv_last 18 player 1 _ (by decide)

theorem payCost_failed (c : CS) (player : Nat) (cost : WCost) (taps : List Nat)
    (remainder : Cost) (h : pay cost (canWaterbend c.ps.s.g player) [] taps = some remainder)
    (unpaid : payS c player remainder = none) : payCost c player cost taps = none := by
  simp [payCost, h, unpaid]

end CR.Waterbend

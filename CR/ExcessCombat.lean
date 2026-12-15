import CR.DmgResult
import CR.ExcessOne
import CR.GameValidP3

/-! # 120.10: excess damage from simultaneous combat hits -/

namespace CR.ExcessCombat
open CR.Gm

def tag : Nat := 170

/-- Use the permanent's characteristics before the damage, and use the
damage actually dealt after replacement and prevention. -/
def excessFor (g : Game) (p : SB.Perm) (hits : List (Nat × Nat)) : Nat :=
  let total := (hits.map (·.2)).sum
  let touch := hits.any fun (source, amount) => amount > 0 && (srcOf g source).has SB.Flag.deathtouch
  let creature := if p.isCreature then ExcessOne.excess total p.tough.toNat p.damage touch else 0
  let walker := if p.pw || p.hasType SB.CT.planeswalker then total - p.loyalty else 0
  let battle := if p.siege || p.hasType SB.CT.battle then total - p.defense else 0
  max creature (max walker battle)

private def objectHits : Event → Option (Nat × Nat × Nat)
  | .dmgObj source target (amount + 1) => some (target, source, amount + 1)
  | _ => none

/-- Emit one excess-damage event per affected permanent whose received
combat damage exceeds at least one of its applicable thresholds. -/
def excessEvents (before : Game) (events : List Event) : List Event :=
  let hits := events.filterMap objectHits
  ((hits.map (·.1)).eraseDups).filterMap fun target => do
    let card ← findBf before target
    let damage := (hits.filterMap fun (victim, source, amount) =>
      if victim == target then some (source, amount) else none)
    let excess := excessFor before card.p damage
    if excess > 0 then some (.ext tag [Int.ofNat target, Int.ofNat excess]) else none

def recordedExcess (target : Nat) : Event → Option Nat
  | .ext kind [victim, amount] =>
    if kind == tag && victim == (target : Int) then some amount.toNat else none
  | _ => none

theorem dealt_batch_reports_excess (g : Game) (events : List Event) (target source amount : Nat)
    (card : GO) (present : Event.dmgObj source target (amount + 1) ∈ events)
    (found : findBf g target = some card)
    (positive : let hits := events.filterMap objectHits
      let damage := hits.filterMap fun (victim, dealer, count) =>
        if victim == target then some (dealer, count) else none
      0 < excessFor g card.p damage) :
    .ext tag [Int.ofNat target, Int.ofNat
      (excessFor g card.p ((events.filterMap objectHits).filterMap fun (victim, dealer, count) =>
        if victim == target then some (dealer, count) else none))] ∈ excessEvents g events := by
  have hit : (target, source, amount + 1) ∈ events.filterMap objectHits :=
    List.mem_filterMap.mpr ⟨_, present, rfl⟩
  apply List.mem_filterMap.mpr
  refine ⟨target, List.mem_eraseDups.mpr (List.mem_map_of_mem hit), ?_⟩
  simp [found]
  simpa using Nat.ne_of_gt positive

theorem no_hits_no_excess (g : Game) : excessEvents g [] = [] := by
  simp [excessEvents]

/-- For an instruction from one source, calculate the initial split before
running either damage event through replacement and prevention. -/
def redirectExcess (source target amount : Nat) (spill : Tgt) : CR.GameValid.EffI :=
  .look (fun g => ((findBf g target).map fun card => excessFor g card.p [(source, amount)]).getD 0) fun excess =>
    let redirected := match spill with
      | .obj card => Prim.dmg card excess
      | .pl player => Prim.dmgPl player excess
    .prims source [.dmg target (amount - excess), redirected]

theorem excess_initial_split (g : Game) (source target amount player : Nat) (card : GO)
    (found : findBf g target = some card) :
    (redirectExcess source target amount (.pl player)).run g =
      (CR.GameValid.EffI.prims source
        [.dmg target (amount - excessFor g card.p [(source, amount)]),
          .dmgPl player (excessFor g card.p [(source, amount)])]).run g := by
  simp [redirectExcess, found, CR.GameValid.EffI.run]

end CR.ExcessCombat

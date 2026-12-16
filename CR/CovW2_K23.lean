import CR.KwHandAct
/-!
# W2 K23: cycling, typecycling, transmute, reinforce on the loop's hand-activation path

The loop activates an ability of a card that is not on the battlefield through `handAct` (R30): only in
its owner's hand, only a "discard this card" ability, the card discarded as the cost (one zone event
hand -> graveyard, a new object). Quantified over every ability table, state and card.
-/
namespace CR.CovW2_K23
open CR CR.Gm CR.GameValid KwHandAct

/-- a discard-this-card ability of a card in its owner's graveyard is not activated (W2c: the graveyard
path takes only graveyard abilities, Ab.zk 1/3, which never discard) -/
theorem gy_disc_refused (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some a) (hd : a.discC = true) : activate abil m c pl src k cs = c := by
  have hz : o.zone = .graveyard := by
    have := List.find?_some hg; simp only [isZ, Bool.and_eq_true, beq_iff_eq] at this; exact this.2.1
  unfold activate actBf handAct findHG
  split; · rfl
  rw [hb]; simp only; rw [hh]; simp only; rw [hg]; simp only [Option.orElse_some]; rw [ha]; simp only
  rw [if_pos (by simp [zoneOK, hz, hd, handOK])]

/-- SCHEMA (113.6m with 702.29b/702.53b/702.77b): a discard-this-card ability exists wherever the card
is (its ability list is the card's) but can be activated only from its owner's hand: on the
battlefield, in the graveyard, or anywhere else that is not the activating player's hand, the
activation does nothing -/
theorem only_from_hand (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (a : Ab) (hd : a.discC = true) :
    (∀ o, findBf c.ps.s.g src = some o → (abil o)[k]? = some a → activate abil m c pl src k cs = c) ∧
    (findBf c.ps.s.g src = none → findHand c.ps.s.g pl src = none →
      (∀ o, c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o → (abil o)[k]? = some a) →
      (∀ o, findCommandAbility c.ps.s.g pl src = some o → (abil o)[k]? = some a) →
      activate abil m c pl src k cs = c) := by
  refine ⟨fun o hf ha => bf_disc_refused abil m c pl src k cs o a hf ha hd, fun hb hh hga hca => ?_⟩
  cases hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) with
  | none =>
    cases hc : findCommandAbility c.ps.s.g pl src with
    | none => exact hand_not_held abil m c pl src k cs hb hh hg hc
    | some o =>
      have found := List.find?_some hc
      have zone : o.zone = .command := by
        simp [findCommandAbility, Bool.and_eq_true, beq_iff_eq] at found
        exact found.1.1.1.2
      simp [activate, hb, handAct, findHG, hh, hg, hc, hca o hc, zoneOK, zone, hd, handOK]
  | some o => exact gy_disc_refused abil m c pl src k cs o a hb hh hg (hga o hg) hd

/-- THEOREM (702.29b): cycling (702.29a ability cycAb) can be activated only from the hand -/
theorem cycling_hand_only (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (mc : Cost) :
    (∀ o, findBf c.ps.s.g src = some o → (abil o)[k]? = some (cycAb mc) → activate abil m c pl src k cs = c) ∧
    (findBf c.ps.s.g src = none → findHand c.ps.s.g pl src = none →
      (∀ o, c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o → (abil o)[k]? = some (cycAb mc)) →
      (∀ o, findCommandAbility c.ps.s.g pl src = some o → (abil o)[k]? = some (cycAb mc)) →
      activate abil m c pl src k cs = c) :=
  only_from_hand abil m c pl src k cs (cycAb mc) rfl

/-- THEOREM (702.53b): transmute likewise -/
theorem transmute_hand_only (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (mc : Cost) :
    (∀ o, findBf c.ps.s.g src = some o → (abil o)[k]? = some (tmAb mc) → activate abil m c pl src k cs = c) ∧
    (findBf c.ps.s.g src = none → findHand c.ps.s.g pl src = none →
      (∀ o, c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o → (abil o)[k]? = some (tmAb mc)) →
      (∀ o, findCommandAbility c.ps.s.g pl src = some o → (abil o)[k]? = some (tmAb mc)) →
      activate abil m c pl src k cs = c) :=
  only_from_hand abil m c pl src k cs (tmAb mc) rfl

/-- THEOREM (702.77b): reinforce likewise -/
theorem reinforce_hand_only (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (mc : Cost) :
    (∀ o, findBf c.ps.s.g src = some o → (abil o)[k]? = some (reinAb mc) → activate abil m c pl src k cs = c) ∧
    (findBf c.ps.s.g src = none → findHand c.ps.s.g pl src = none →
      (∀ o, c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o → (abil o)[k]? = some (reinAb mc)) →
      (∀ o, findCommandAbility c.ps.s.g pl src = some o → (abil o)[k]? = some (reinAb mc)) →
      activate abil m c pl src k cs = c) :=
  only_from_hand abil m c pl src k cs (reinAb mc) rfl

/-- THEOREM (702.29c, 702.29d): cycling a card discards it to pay the cost: the activation logs exactly
ONE event for it, the zone event hand -> graveyard naming the card and its new object (the one a "when
you cycle this card" or "whenever a player cycles or discards a card" ability reads, from the zone the
card ends up in), and nothing else -/
theorem cycle_one_event (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some (cycAb mc)) (ht : mayCast false m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hm : payS c pl (handActivationCost c.ps.s pl src k (cycAb mc)) = some p') (hc : c.ps.s.g.sourceCostZ src .graveyard = some .graveyard) :
    ∃ e, (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [e] ∧ e = .zone src c.ps.s.g.fresh .hand .graveyard :=
  ⟨_, (cycle_run abil m c pl src k cs o mc p' hp hb hh ha ht hm hc).2, rfl⟩

/-- 702.29e typecycling "[Type]cycling [cost]": a discard-this-card ability (the cycling shape) whose
effect searches for a card of the type -/
def tcycAb (mc : Cost) : Ab := cycAb mc

/-- THEOREM (702.29e, 702.29f): a typecycling ability is a cycling ability: same cost shape (passes the
hand path's check), activated and paid exactly like cycling (the card discarded, one hand -> graveyard
event, the ability on the stack), so whatever triggers on cycling triggers on it -/
theorem typecycling_is_cycling (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some (tcycAb mc)) (ht : mayCast false m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hm : payS c pl (handActivationCost c.ps.s pl src k (cycAb mc)) = some p') (hc : c.ps.s.g.sourceCostZ src .graveyard = some .graveyard) :
    handOK (tcycAb mc) = true ∧
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .hand .graveyard] :=
  ⟨rfl, cycle_run abil m c pl src k cs o mc p' hp hb hh ha ht hm hc⟩

end CR.CovW2_K23

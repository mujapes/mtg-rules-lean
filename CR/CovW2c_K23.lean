import CR.KwHandAct
import CR.GameValidAllP4
/-!
# W2c K23: abilities that function in the graveyard or in the hand (Ab.zk) on the loop's activation path

W2c hub pass (GameActivate): an ability of a card that is not on the battlefield is looked up in its
owner's hand, else in their graveyard (`findHG`), and is activated only where it functions
(`zoneOK`, by Ab.zk): zk 0 a discard-this-card ability in the hand (R30), zk 1 a graveyard ability whose
cost exiles the card ("exile this card from your graveyard": scavenge, embalm, eternalize, encore), zk 2
a hand ability keeping the card (ninjutsu, forecast), zk 3 a graveyard ability keeping the card
(unearth). The cost's move of the card is `selfCost`. Quantified over every ability table and state.
-/
namespace CR.CovW2c_K23
open CR CR.Gm CR.GameValid KwHandAct

/-- the loop's activation from the graveyard, when the card is not in the hand -/
theorem gy_run (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some a) (hz : a.zk = 1 ∨ a.zk = 3) (hd : a.discC = false) (hf : permFree a = true)
    (ht : mayCast a.sorc m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true) (hm : payS c pl (handActivationCost c.ps.s pl src k a) = some p') :
    activate abil m c pl src k cs =
      { ps := { c.ps with s := { c.ps.s with g := selfCost a c.ps.s.g pl src, stack := (src, 2 * k + 1) :: c.ps.s.stack, eActivationX := recordActivationX c.ps.s pl src k a }, passes := 0 },
        pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS } := by
  have hzo : o.zone = .graveyard := by
    have := List.find?_some hg; simp only [isZ, Bool.and_eq_true, beq_iff_eq] at this; exact this.2.1
  have hok : zoneOK a o = true := by unfold zoneOK; rw [if_pos hz]; simp [hzo, hd, hf]
  unfold activate actBf handAct findHG
  rw [if_neg (by simp [hp]), hb]; simp only; rw [hh]; simp only; rw [hg]; simp only [Option.orElse_some]; rw [ha]; simp only
  rw [if_neg (by simp [hok, ht]), hm]

/-- exiling the card from the graveyard as the cost: one zone event graveyard -> exile, a new object -/
theorem exile_event (a : Ab) (g : Game) (pl src : Nat) (o : GO) (h1 : a.zk = 1)
    (hg : g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (hc : g.sourceCostZ src .exile = some .exile) :   -- R10: the one step leaves the cost event as written
    (selfCost a g pl src).evs = g.evs ++ [.zone src g.fresh .graveyard .exile] ∧ (selfCost a g pl src).fresh = g.fresh + 1 := by
  have hp : ∀ x, selfQ a pl src x = (fun o : GO => o.p.id == src && isZ .graveyard pl o) x := by
    intro x
    simp only [selfQ, selfP, if_pos h1, isZ]
    cases x.zone <;> cases x.p.id == src <;> cases holderOf x == pl <;> rfl
  obtain ⟨r, hr, he⟩ := firstTo_find _ _ .exile g.fresh hp g.objs o hg
  have ho := List.find?_some hg
  simp only [isZ, Bool.and_eq_true, beq_iff_eq] at ho
  have hz : selfZ a = .exile := by simp [selfZ, h1]
  simp only [selfCost, h1, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ite_false, hz, hc, moveActivationSource_other _ _ .exile (by decide) (by decide), recordDiscard, recordDiscardAt]
  obtain ⟨e1, e2⟩ := moveFirst_event _ _ g r hr
  refine ⟨?_, e1⟩
  rw [e2, he, ho.1, ho.2.1]

private theorem keep_self (a : Ab) (g : Game) (pl src : Nat) (h : (a.zk = 2 ∨ a.zk = 3) ∨ a.zk = 4) :
    selfCost a g pl src = if a.forecast && a.zk == 2 then revealForecast g src else g := by
  have hq : ∀ x, selfQ a pl src x = false := by
    intro x; unfold selfQ selfP
    have h1 : a.zk ≠ 1 := by omega
    rw [if_neg h1, if_pos h]; simp
  by_cases revealed : (a.forecast && a.zk == 2) = true
  · simp [selfCost, revealed]
  simp only [selfCost, Bool.eq_false_iff.mpr revealed, Bool.false_eq_true, ite_false]
  split
  · rfl
  rename_i z _
  unfold moveActivationSource
  split
  · have absent : g.objs.find? (selfQ a pl src) = none := by simp [List.find?_eq_none, hq]
    rw [absent]; exact recordDiscard_same g pl src
  unfold moveFirst
  have : ∀ (l : List GO) (f : Nat), firstTo (selfQ a pl src) z f l = none := by
    intro l f; induction l with
    | nil => rfl
    | cons x xs ih => simp only [firstTo, hq, Bool.false_eq_true, ite_false, ih, Option.map_none]
  rw [this]
  change recordDiscard g (revealActivationDiscard g g z) pl src = g
  rw [revealActivationDiscard_same, recordDiscard_same]

/-- A hand or graveyard ability that keeps its source moves no card. -/
theorem keep_same (a : Ab) (g : Game) (pl src : Nat) (h : a.zk = 2 ∨ a.zk = 3) :
    selfCost a g pl src = if a.forecast && a.zk == 2 then revealForecast g src else g :=
  keep_self a g pl src (Or.inl h)

/-- A face-up command object can supply an activation without moving its
source card. The normal activation path still pays the mana cost. -/
theorem command_activation (abil : GO → List Ab) (m : Bool) (c : CS)
    (pl src k : Nat) (choices : List Nat) (o : GO) (a : Ab) (pool : Mana)
    (hp : seatAllowed c.ps.s.g c.ps.holder pl = true)
    (hb : findBf c.ps.s.g src = none)
    (hh : findHG c.ps.s.g pl src = some o) (ha : (abil o)[k]? = some a)
    (zone : a.zk = 4) (shape : zoneOK a o = true)
    (timing : mayCast a.sorc m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (paid : payS c pl (handActivationCost c.ps.s pl src k a) = some pool) :
    let next := activate abil m c pl src k choices
    next.ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
      next.ps.s.g = c.ps.s.g ∧ next.pools = c.pools.set pl pool := by
  simp [activate, handAct, hp, hb, hh, ha, shape, timing, paid, zone, keep_self a c.ps.s.g pl src (Or.inr zone)]

theorem command_activation_hidden (g : Game) (pl id : Nat) (hidden : downNow g id = true) :
    findCommandAbility g pl id = none := by
  simp [findCommandAbility, hidden]

/-- THEOREM (113.6b, 113.6j): an ability that functions only in the graveyard (one whose cost exiles the
card from there) is activated from its owner's graveyard and not from the hand; a hand ability is not
activated from the graveyard -/
theorem graveyard_only (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o) (ha : (abil o)[k]? = some a)
    (hz : a.zk = 1 ∨ a.zk = 3) : activate abil m c pl src k cs = c := by
  have hzo : o.zone = .hand := by have := List.find?_some hh; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
  unfold activate actBf handAct findHG
  split; · rfl
  rw [hb]; simp only; rw [hh]; simp only; rw [ha]; simp only
  rw [if_pos (by unfold zoneOK; rw [if_pos hz]; simp [hzo])]

/-- THEOREM (702.97a scavenge, 702.128a embalm, 702.129a eternalize, 702.141a encore): "[Cost], Exile
this card from your graveyard: [effect]" functions only while the card is in a graveyard: activated
there by its owner with priority, the card is exiled as the cost (one zone event graveyard -> exile)
and the ability waits on the stack (its effect is the card data's, resolving independently of the
card, 113.7a) -/
theorem exile_from_gy (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some a) (hz : a.zk = 1) (hd : a.discC = false) (hf : permFree a = true)
    (ht : mayCast a.sorc m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true) (hm : payS c pl (handActivationCost c.ps.s pl src k a) = some p')
    (hc : c.ps.s.g.sourceCostZ src .exile = some .exile) :
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .graveyard .exile] := by
  rw [gy_run abil m c pl src k cs o a p' hp hb hh hg ha (.inl hz) hd hf ht hm]
  exact ⟨rfl, (exile_event a c.ps.s.g pl src o hz hg hc).1⟩

/-- THEOREM (702.84a): unearth "[Cost]: Return this card from your graveyard to the battlefield ...":
activated only while the card is in its owner's graveyard (from the hand it is refused); the cost
leaves the card where it is (the board is unchanged) and the ability waits on the stack -/
theorem unearth_from_gy (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some a) (hz : a.zk = 3) (hd : a.discC = false) (hf : permFree a = true)
    (ht : mayCast a.sorc m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true) (hm : payS c pl (handActivationCost c.ps.s pl src k a) = some p') :
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    (activate abil m c pl src k cs).ps.s.g = c.ps.s.g := by
  rw [gy_run abil m c pl src k cs o a p' hp hb hh hg ha (.inr hz) hd hf ht hm]
  exact ⟨rfl, by simpa [hz] using keep_same a c.ps.s.g pl src (.inr hz)⟩

/-- THEOREM (702.49a, 702.57a): an ability that functions only in the hand and keeps the card there
(ninjutsu, forecast): activated from its owner's hand, the card stays in the hand (the board is
unchanged by the cost's card part) and the ability waits on the stack; from the graveyard it is refused -/
theorem hand_keep (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some a) (hz : a.zk = 2) (hd : a.discC = false) (hf : permFree a = true)
    (ht : mayCast a.sorc m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true) (hm : payS c pl (handActivationCost c.ps.s pl src k a) = some p') :
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    (activate abil m c pl src k cs).ps.s.g =
      if a.forecast then revealForecast c.ps.s.g src else c.ps.s.g := by
  have hzo : o.zone = .hand := by have := List.find?_some hh; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
  have hok : zoneOK a o = true := by unfold zoneOK; rw [if_neg (by omega), if_pos hz]; simp [hzo, hd, hf]
  have e : activate abil m c pl src k cs =
      { ps := { c.ps with s := { c.ps.s with g := selfCost a c.ps.s.g pl src, stack := (src, 2 * k + 1) :: c.ps.s.stack, eActivationX := recordActivationX c.ps.s pl src k a }, passes := 0 },
        pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS } := by
    unfold activate actBf handAct findHG
    rw [if_neg (by simp [hp]), hb]; simp only; rw [hh]; simp only; rw [ha]; simp only
    rw [if_neg (by simp [hok, ht]), hm]
  rw [e]; exact ⟨rfl, by simpa [hz] using keep_same a c.ps.s.g pl src (.inl hz)⟩

/-! ## the keywords' abilities as loop data (graveyard abilities: activate only as a sorcery) -/

/-- "[Cost], Exile this card from your graveyard: ... Activate only as a sorcery." -/
def gyExileAb (mc : Cost) : Ab := { mana := mc, zk := 1, sorc := true }

/-- SCHEMA: such an ability is activated from its owner's graveyard only as a sorcery: with priority in
its owner's main phase on an empty stack the card is exiled and the ability waits on the stack; at any
other time nothing happens -/
theorem gy_exile_sorcery (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some (gyExileAb mc))
    (hm : payS c pl (handActivationCost c.ps.s pl src k (gyExileAb mc)) = some p') (hc : c.ps.s.g.sourceCostZ src .exile = some .exile) :
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true →
      (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
      (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .graveyard .exile]) ∧
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false → activate abil m c pl src k cs = c) := by
  refine ⟨fun ht => exile_from_gy abil m c pl src k cs o (gyExileAb mc) p' hp hb hh hg ha rfl rfl rfl ht hm hc, fun ht => ?_⟩
  unfold activate actBf handAct findHG
  rw [if_neg (by simp [hp]), hb]; simp only; rw [hh]; simp only; rw [hg]; simp only [Option.orElse_some]; rw [ha]; simp only
  rw [if_pos (by simp [gyExileAb, ht])]

/-- THEOREM (702.97a): scavenge "[Cost], Exile this card from your graveyard: Put +1/+1 counters ...
Activate only as a sorcery" -/
theorem scavenge (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some (gyExileAb mc))
    (hm : payS c pl (handActivationCost c.ps.s pl src k (gyExileAb mc)) = some p') (hc : c.ps.s.g.sourceCostZ src .exile = some .exile) :
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true →
      (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
      (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .graveyard .exile]) ∧
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false → activate abil m c pl src k cs = c) :=
  gy_exile_sorcery abil m c pl src k cs o mc p' hp hb hh hg ha hm hc

/-- THEOREM (702.128a): embalm, the same activation ("[Cost], Exile this card from your graveyard: Create a
token copy ... Activate only as a sorcery") -/
theorem embalm (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some (gyExileAb mc))
    (hm : payS c pl (handActivationCost c.ps.s pl src k (gyExileAb mc)) = some p') (hc : c.ps.s.g.sourceCostZ src .exile = some .exile) :
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true →
      (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
      (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .graveyard .exile]) ∧
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false → activate abil m c pl src k cs = c) :=
  gy_exile_sorcery abil m c pl src k cs o mc p' hp hb hh hg ha hm hc

/-- THEOREM (702.129a): eternalize, the same activation -/
theorem eternalize (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some (gyExileAb mc))
    (hm : payS c pl (handActivationCost c.ps.s pl src k (gyExileAb mc)) = some p') (hc : c.ps.s.g.sourceCostZ src .exile = some .exile) :
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true →
      (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
      (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .graveyard .exile]) ∧
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false → activate abil m c pl src k cs = c) :=
  gy_exile_sorcery abil m c pl src k cs o mc p' hp hb hh hg ha hm hc

/-- THEOREM (702.141a): encore, the same activation ("[Cost], Exile this card from your graveyard: For each
opponent, create a token copy ... Activate only as a sorcery") -/
theorem encore (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some (gyExileAb mc))
    (hm : payS c pl (handActivationCost c.ps.s pl src k (gyExileAb mc)) = some p') (hc : c.ps.s.g.sourceCostZ src .exile = some .exile) :
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true →
      (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
      (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .graveyard .exile]) ∧
    (mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false → activate abil m c pl src k cs = c) :=
  gy_exile_sorcery abil m c pl src k cs o mc p' hp hb hh hg ha hm hc

/-- unearth "[Cost]: Return this card from your graveyard to the battlefield ... Activate only as a sorcery" -/
def unearthAb (mc : Cost) : Ab := { mana := mc, zk := 3, sorc := true }

/-- THEOREM (702.84a): unearth functions while the card is in a graveyard: activated there (only as a
sorcery: with priority in its owner's main phase on an empty stack) the card stays where it is until the
ability resolves; from the hand it is refused -/
theorem unearth (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = some o)
    (ha : (abil o)[k]? = some (unearthAb mc))
    (hm : payS c pl (handActivationCost c.ps.s pl src k (unearthAb mc)) = some p')
    (ht : mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true) :
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    (activate abil m c pl src k cs).ps.s.g = c.ps.s.g :=
  unearth_from_gy abil m c pl src k cs o (unearthAb mc) p' hp hb hh hg ha rfl rfl rfl ht hm

/-- forecast "Forecast — [Activated ability]": activated only from its owner's hand, the card revealed
(it stays in the hand) -/
def forecastAb (mc : Cost) : Ab := { mana := mc, zk := 2, perTurn := some 1, forecast := true }

/-- THEOREM (702.57a): a forecast ability can be activated only from a player's hand: there the card stays
in the hand and the ability waits on the stack; on the battlefield or in the graveyard it is refused -/
theorem forecast_hand (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some (forecastAb mc))
    (hm : payS c pl (handActivationCost c.ps.s pl src k (forecastAb mc)) = some p')
    (ht : mayCast false m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true) :
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    (activate abil m c pl src k cs).ps.s.g = revealForecast c.ps.s.g src :=
  hand_keep abil m c pl src k cs o (forecastAb mc) p' hp hb hh ha rfl rfl rfl ht hm

/-- Install the upkeep window for the card data's forecast indices. -/
def forecastRules (rules : Rules) (isForecast : GO → Nat → Bool) : Rules :=
  { rules with actWhen := fun o k pos g => rules.actWhen o k pos g &&
      (!isForecast o k || (pos.step == .upkeep && seatAllowed g pos.active o.owner)) }

theorem forecast_outside_upkeep (rules : Rules) (isForecast : GO → Nat → Bool)
    (s : GameValidAll.FC) (player source index : Nat) (costs : List Nat) (o : GO)
    (noBattlefield : findBf s.cc.c.ps.s.g source = none)
    (found : objById s.cc.c.ps.s.g source = some o) (hand : o.zone = .hand)
    (forecast : isForecast o index = true) (notUpkeep : s.pos.step ≠ .upkeep) :
    GameValidAll.actBlocked (forecastRules rules isForecast) s (.act player source index costs) = true := by
  simp [GameValidAll.actBlocked, forecastRules, noBattlefield, found, hand, forecast, notUpkeep]

theorem forecast_used (rules : Rules) (s : GameValidAll.FC) (player source index : Nat)
    (costs : List Nat) (o : GO) (mana : Cost)
    (noBattlefield : findBf s.cc.c.ps.s.g source = none)
    (found : objById s.cc.c.ps.s.g source = some o) (hand : o.zone = .hand)
    (selected : (abNow rules.ab s.cc.c.ps.s.g o.p)[index]? = some (forecastAb mana))
    (prior : 1 ≤ (s.acts.filter (· == (source, index))).length) :
    GameValidAll.actBlocked rules s (.act player source index costs) = true := by
  simp [GameValidAll.actBlocked, noBattlefield, found, hand, selected, forecastAb, prior]

end CR.CovW2c_K23

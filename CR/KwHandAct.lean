import CR.KwSearchLoop
import CR.KwCtrLoop
import CR.GameValidStackP4
/-!
# Activated abilities from the hand with "discard this card" (R30, GAPS 334): cycling 702.29a,
transmute 702.53a, reinforce 702.77a on the loop

R30 hub: `Gm.Ab.discC` marks "discard this card" in an activated ability's cost. `Gm.activate`
with a source that is not on the battlefield goes to `Gm.handAct`: the card must be in the
activating player's hand (113.6m: an ability whose cost moves the object out of a zone functions
only in that zone; 113.6j), the ability must be a discard-self ability, the timing (602.5d) and
the mana (601.2g-h) must be paid, then the card is discarded (701.9a, the loop's own discard
instruction EffI.first .graveyard, a new object 400.7) and (src, 2k+1) goes on the stack. The
ability resolves independently of its source (113.7a, R.eff keyed by (src, 2k+1)). On the
battlefield a discard-self ability is refused (its cost can't be paid there).
* hand_run: the full successful activation, as the loop computes it
* hand_needs_disc: an ability without "discard this card" can't be activated from the hand
* hand_not_held: a card that is not in the activating player's hand (another player's hand, a
  library, the graveyard) gives no activation
* bf_disc_refused: a permanent's discard-self ability can't be activated on the battlefield
* hand_perm_cost_refused: {T}/{Q}/crew/loyalty/sacrifice/counter cost parts can't be paid from the hand
* disc_event: the discard is logged as one zone event hand -> graveyard with the new id (603.6, 400.7)
* cycAb/tmAb/reinAb: the three keywords' activated abilities as loop data; cyc_ok/tm_ok/rein_ok:
  each passes the hand path's shape check; tm_sorcery: transmute only at sorcery speed.
-/
namespace CR.KwHandAct
open CR CR.Gm CR.GameValid

abbrev handShape (a : Ab) : Bool := handOK a

/-- THEOREM (602.2, 113.6m, 701.9a): the activation from the hand, as the loop computes it -/
theorem hand_run (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some a) (hs : handOK a = true) (hz : a.zk = 0)
    (ht : mayCast a.sorc m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true) (hm : payS c pl (handActivationCost c.ps.s pl src k a) = some p') :
    activate abil m c pl src k cs =
      { ps := { c.ps with s := { c.ps.s with g := discSelf c.ps.s.g pl src, stack := (src, 2 * k + 1) :: c.ps.s.stack, eActivationX := recordActivationX c.ps.s pl src k a }, passes := 0 },
        pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS } := by
  have hzh : o.zone = .hand := by have := List.find?_some hh; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
  have hzo : zoneOK a o = true := by simp [zoneOK, hz, hzh, hs]
  rw [← selfCost_disc a c.ps.s.g pl src hz]
  unfold activate actBf handAct findHG
  rw [if_neg (by simp [hp]), hb]; simp only; rw [hh]; simp only; rw [ha]; simp only
  rw [if_neg (by simp [hzo, ht]), hm]

/-- THEOREM (113.6m): an ability without "discard this card" is not activated from the hand -/
theorem hand_needs_disc (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some a) (hd : a.discC = false) (hz : a.zk = 0) : activate abil m c pl src k cs = c := by
  unfold activate actBf handAct findHG
  split; · rfl
  rw [hb]; simp only; rw [hh]; simp only; rw [ha]; simp only; rw [if_pos (by simp [zoneOK, hz, handOK, hd])]

/-- THEOREM (113.6m, 602.2): no activation if the source cannot be found
in the battlefield, hand, graveyard, or command zone. -/
theorem hand_not_held (abil m) (c : CS) (pl src k : Nat) (cs : List Nat)
    (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = none)
    (hg : c.ps.s.g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o) = none)
    (hc : findCommandAbility c.ps.s.g pl src = none) : activate abil m c pl src k cs = c := by
  unfold activate actBf handAct findHG
  split; · rfl
  simp [hb, hh, hg, hc]

/-- THEOREM (113.6m, 601.2h): a discard-self ability is refused on the battlefield -/
theorem bf_disc_refused (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (ha : (abil o)[k]? = some a) (hd : a.discC = true) :
    activate abil m c pl src k cs = c := by
  unfold activate actBf
  split; · rfl
  rw [hf]; simp only
  split; · rfl
  rw [ha]; simp only
  split; · rfl
  rw [if_pos (by simp [hd])]

/-- THEOREM (601.2h, 602.2b): a cost part only a permanent can pay refuses the hand activation -/
theorem hand_perm_cost_refused (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some a) (hs : handOK a = false) (hz : a.zk = 0) : activate abil m c pl src k cs = c := by
  unfold activate actBf handAct findHG
  split; · rfl
  rw [hb]; simp only; rw [hh]; simp only; rw [ha]; simp only
  rw [if_pos (by simp [zoneOK, hz, hs])]

/-- the first object of a list found by an equivalent query is the one firstTo moves -/
theorem firstTo_find (q p : GO → Bool) (z : Zone) (f : Nat) (hq : ∀ x, q x = p x) :
    ∀ (l : List GO) (o : GO), l.find? p = some o → ∃ r, firstTo q z f l = some r ∧ r.2 = .zone o.p.id f o.zone z
  | [], o, h => by simp at h
  | x :: xs, o, h => by
    simp only [firstTo, hq]
    by_cases hx : p x = true
    · rw [List.find?_cons_of_pos hx] at h; cases h; simp [hx]
    · rw [List.find?_cons_of_neg hx] at h
      obtain ⟨r, hr, he⟩ := firstTo_find q p z f hq xs o h
      simp only [Bool.not_eq_true] at hx; simp [hx, hr, he]

/-- THEOREM (701.9a, 400.7, 603.6): discarding the source is one zone event hand -> graveyard, new id -/
theorem disc_event (g : Game) (pl src : Nat) (o : GO) (hh : findHand g pl src = some o)
    (hc : g.sourceCostZ src .graveyard = some .graveyard) :   -- R10: the one step leaves the discard as written
    (discSelf g pl src).evs = g.evs ++ [.zone src g.fresh .hand .graveyard] ∧ (discSelf g pl src).fresh = g.fresh + 1 := by
  have hp : ∀ x, (fun o : GO => o.zone != .stack && (o.p.id == src && isZ .hand pl o)) x =
      (fun o : GO => o.p.id == src && o.zone == .hand && holderOf o == pl) x := by
    intro x
    show (x.zone != .stack && (x.p.id == src && (x.zone == .hand && holderOf x == pl))) = (x.p.id == src && x.zone == .hand && holderOf x == pl)
    cases x.zone <;> cases x.p.id == src <;> cases holderOf x == pl <;> rfl
  obtain ⟨r, hr, he⟩ := firstTo_find _ _ .graveyard g.fresh hp g.objs o hh
  have ho := List.find?_some hh
  simp only [Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨e1, e2⟩ := moveFirst_event _ _ g r hr
  unfold discSelf; simp only [hc, moveActivationSource_other _ _ .graveyard (by decide) (by decide)]; simp only [recordDiscard, recordDiscardAt]
  refine ⟨?_, e1⟩
  rw [e2, he, ho.1.1, ho.1.2]

/-- A discard-self cost opens Mayhem for the resulting graveyard identity. -/
theorem disc_mayhem_receipt (g : Game) (pl src : Nat) (o : GO)
    (hh : findHand g pl src = some o) (hc : g.sourceCostZ src .graveyard = some .graveyard) :
    wasDiscardedThisTurn (discSelf g pl src) pl g.fresh = true := by
  have he := (disc_event g pl src o hh hc).1
  unfold discSelf at he ⊢
  simp only [hc, moveActivationSource_other _ _ .graveyard (by decide) (by decide)] at he ⊢
  simp only [wasDiscardedThisTurn, recordDiscard, recordDiscardAt, if_pos rfl]
  change (moveFirst _ .graveyard g).evs = _ at he
  rw [he, List.getElem?_append_right (by omega)]
  simp

/-- 702.29a cycling "[cost], Discard this card: Draw a card." -/
def cycAb (m : Cost) : Ab := { mana := m, discC := true }
def cycE (pl : Nat) : EffI := .draw pl

/-- 702.53a transmute "[cost], Discard this card: search ... Activate only as a sorcery." (effect: KwSearchLoop.tmE) -/
def tmAb (m : Cost) : Ab := { mana := m, discC := true, sorc := true }

/-- 702.77a reinforce "N—[cost], Discard this card: Put N +1/+1 counters on target creature." (effect: KwCtrLoop.reinE) -/
def reinAb (m : Cost) : Ab := { mana := m, discC := true }

theorem cyc_ok (m : Cost) : handShape (cycAb m) = true := rfl
theorem tm_ok (m : Cost) : handShape (tmAb m) = true := rfl
theorem rein_ok (m : Cost) : handShape (reinAb m) = true := rfl

/-- THEOREM (702.53a, 307.1): transmute only when a sorcery could be cast -/
theorem tm_sorcery (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some (tmAb mc)) (ht : mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    activate abil m c pl src k cs = c := by
  unfold activate actBf handAct findHG
  rw [if_neg (by simp [hp]), hb]; simp only; rw [hh]; simp only; rw [ha]; simp only
  rw [if_pos (by simp [tmAb, ht])]

/-- THEOREM (702.29a, 701.9a): a cycled card leaves the hand for the graveyard and the ability waits on the stack -/
theorem cycle_run (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (mc : Cost) (p' : Mana)
    (hp : c.ps.holder = pl) (hb : findBf c.ps.s.g src = none) (hh : findHand c.ps.s.g pl src = some o)
    (ha : (abil o)[k]? = some (cycAb mc)) (ht : mayCast false m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hm : payS c pl (handActivationCost c.ps.s pl src k (cycAb mc)) = some p')
    (hc : c.ps.s.g.sourceCostZ src .graveyard = some .graveyard) :
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    (activate abil m c pl src k cs).ps.s.g.evs = c.ps.s.g.evs ++ [.zone src c.ps.s.g.fresh .hand .graveyard] := by
  rw [hand_run abil m c pl src k cs o (cycAb mc) p' hp hb hh ha rfl rfl ht hm]
  exact ⟨rfl, (disc_event _ _ _ o hh hc).1⟩

end CR.KwHandAct

import CR.ManaTrigLoop
/-!
# R113: the machine's mana pool (CS.pools) on its own functions (no hub edit)

R112's "no mana pool" was wrong: the loop's cast state `CS` carries a per-seat pool `pools : List Mana`
(W U B R G C); the loop's mana move (`Move.apply (.mana ..)` = `activateMana`, with triggered mana
abilities `mTrig`) adds to it at once without the stack; the real cast (`Gm.cast`, run by `Move.apply
(.cast ..)`) pays the total cost from it (`payS`/`Casting.pay`: coloured by colour, {C} by colourless,
generic by any) and is not begun when it can't; `fcstep` empties every pool when a step/phase ends
(`emptyPoolsK`, 500.4). Theorems here are about those functions, for every state.

* 106.12   tapping for mana: the {T} mana ability taps its source and its mana is in the pool (`tap_for_mana`)
* 106.12a  mana of abilities that trigger on "tapped for mana" is added in that same move (`tapped_trig_same_move`)
* 117.1d   a mana ability may be activated with priority OR while a mana payment is asked for (`mana_when_paying`)
* 605.3    activating a mana ability: pool grows, stack and priority holder untouched (`mana_act_exceptions`)
* 605.2    an ability producing no mana still resolves as a mana ability: no stack, pool unchanged (`mana_zero_still_mana`)
* 118.1 / 118.3  a cast whose cost can't be paid from the pool is not taken: the state is unchanged (`cast_unpayable`)
* 106.1 (`cast_spends`), 118.3c (`cast_no_forced_mana`), 605.5 (`nonmana_uses_stack`)
* 118.5a   a spell costing {0} is still cast by the cast action: it goes on the stack, the pool is untouched (`cast_zero_cost`)
-/
namespace CR.CovR113
open CR CR.Gm CR.GameValid

theorem pay_zero (m : Mana) : pay m { colored := {}, generic := 0 } = some m := by
  cases m; simp [pay, spend, ofList]

/-- THEOREM (106.12): a mana ability with {T} in its cost taps its source and adds its mana
(plus triggered mana) to the controller's pool, in one move -/
theorem tap_for_mana (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some a) (hT : a.tapC = true) (ht : tapOK o = true) (free : detained c.ps.s.g src = false) :
    (Move.apply R (.mana pl src k paying) c).ps.s.g.objs = (setTap c.ps.s.g src true).objs ∧
    (Move.apply R (.mana pl src k paying) c).pools =
      c.pools.set pl ((c.pools.getD pl {}).add (mTrig R c.ps.s.g o a).out) := by
  refine ⟨?_, ManaTrigLoop.mana_trig_pool R c pl src k paying o a hw hf hc allowed ha (by simp [ht]) free⟩
  show (activateMana _ paying c pl src k).ps.s.g.objs = _
  unfold activateMana; rw [if_neg (by rcases hw with h | h <;> simp [h])]; rw [hf]
  simp only [hc, ne_eq, not_true_eq_false, if_false]
  simp [ha, allowed, ManaTrigLoop.mTrig_tap, hT, ht, free]

/-- THEOREM (106.12a): the mana of the abilities that trigger on the source being tapped for mana
(R.mtrig) is in the pool after the very move that tapped it; nothing went on the stack or waits -/
theorem tapped_trig_same_move (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some a) (hT : a.tapC = true) (ht : tapOK o = true) (free : detained c.ps.s.g src = false)
    (hl : pl < c.pools.length) :
    (Move.apply R (.mana pl src k paying) c).pools.getD pl {} =
      (c.pools.getD pl {}).add (mTrig R c.ps.s.g o a).out ∧
    (Move.apply R (.mana pl src k paying) c).ps.s.g.objs = (setTap c.ps.s.g src true).objs ∧
    (Move.apply R (.mana pl src k paying) c).ps.s.stack = c.ps.s.stack ∧
    (Move.apply R (.mana pl src k paying) c).ps.s.pend = c.ps.s.pend := by
  have h := tap_for_mana R c pl src k paying o a hw hf hc allowed ha hT ht free
  refine ⟨?_, h.1, ManaTrigLoop.mana_trig_no_stack R c pl src k paying⟩
  rw [h.2]; simp [List.getD_eq_getElem?_getD, hl]

/-- THEOREM (117.1d): a player may activate a mana ability while holding priority or while a mana
payment is asked of them (paying), even without priority: either way the mana is in the pool;
neither: nothing happens -/
theorem mana_when_paying (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false) :
    (Move.apply R (.mana pl src k paying) c).pools =
      c.pools.set pl ((c.pools.getD pl {}).add (mTrig R c.ps.s.g o a).out) ∧
    (seatAllowed c.ps.s.g c.ps.holder pl = false → paying = false → Move.apply R (.mana pl src k paying) c = c) := by
  refine ⟨ManaTrigLoop.mana_trig_pool R c pl src k paying o a hw hf hc allowed ha ht free, fun h1 h2 => ?_⟩
  subst h2; exact ManaAbilityLoop.mana_needs_window _ c pl src k h1

/-- THEOREM (605.3): activating a mana ability follows activation (controller, {T} cost) but it
resolves at once: the pool grows, the stack and the priority holder stay -/
theorem mana_act_exceptions (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false) :
    (Move.apply R (.mana pl src k paying) c).pools =
      c.pools.set pl ((c.pools.getD pl {}).add (mTrig R c.ps.s.g o a).out) ∧
    (Move.apply R (.mana pl src k paying) c).ps.s.stack = c.ps.s.stack ∧
    (Move.apply R (.mana pl src k paying) c).ps.holder = c.ps.holder :=
  ⟨ManaTrigLoop.mana_trig_pool R c pl src k paying o a hw hf hc allowed ha ht free,
    (ManaTrigLoop.mana_trig_no_stack R c pl src k paying).1,
    (mana_no_stack _ paying c pl src k).2⟩

/-- THEOREM (605.2): a mana ability that produces no mana now is still handled as a mana ability:
no stack, the pool keeps its contents -/
theorem mana_zero_still_mana (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false)
    (h0 : (mTrig R c.ps.s.g o a).out = {}) :
    (Move.apply R (.mana pl src k paying) c).pools = c.pools.set pl (c.pools.getD pl {}) ∧
    (Move.apply R (.mana pl src k paying) c).ps.s.stack = c.ps.s.stack := by
  refine ⟨?_, (ManaTrigLoop.mana_trig_no_stack R c pl src k paying).1⟩
  rw [ManaTrigLoop.mana_trig_pool R c pl src k paying o a hw hf hc allowed ha ht free, h0]
  generalize c.pools.getD pl {} = m; cases m; simp [Mana.add]

/-- THEOREM (118.1, 118.3): the cast action needs its cost paid: when the caster's pool can't pay
the total cost, the cast is not taken and the state is unchanged -/
theorem cast_unpayable (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) (o : GO)
    (hf : findCast c.ps.s.g pl i = some o) (hp : spellPay c pl i o (cost o.p.name) = none) :
    Gm.cast cost sorc m c pl i = c := by
  unfold Gm.cast; split
  · rfl
  · rw [hf]; simp only; split
    · rfl
    · rw [hp]

/-- THEOREM (118.5a): a spell costing {0} is cast like any other: the cast action puts it on the
stack (new id on top, the caster keeps priority) and the pool is untouched -/
theorem cast_zero_cost (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) (o : GO)
    (hh : c.ps.holder = pl) (hf : findHand c.ps.s.g pl i = some o)
    (ht : mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hz : cost o.p.name = { colored := {}, generic := 0 }) :
    (Gm.cast cost sorc m c pl i).ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack ∧
    (Gm.cast cost sorc m c pl i).ps.holder = pl ∧
    (Gm.cast cost sorc m c pl i).pools = c.pools.set pl (c.pools.getD pl {}) := by
  have hp : payS c pl (cost o.p.name) = some (c.pools.getD pl {}) := by
    rw [hz]; simp [payS, Cost.allMana, pay_zero]
  have := cast_ok cost sorc m c pl i o _ hh hf ht hp
  refine ⟨this.1, this.2.1, ?_⟩
  unfold Gm.cast; rw [if_neg (by simp [hh]), findCast_of_hand _ _ _ _ hf]; simp only
  rw [if_neg (by simp [ht]), spellPay_findHand _ _ _ _ _ hf, hp]

/-- THEOREM (106.1): players spend mana to pay costs: after a cast the caster's pool is what was left
after paying, and pool + spent = the pool before (no mana made or lost) -/
theorem cast_spends (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) (o : GO) (p' : Mana)
    (hh : c.ps.holder = pl) (hf : findHand c.ps.s.g pl i = some o)
    (ht : mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hp : payS c pl (cost o.p.name) = some p') :
    (Gm.cast cost sorc m c pl i).pools = c.pools.set pl p' ∧
    p'.total + (cost o.p.name).allMana.colored.total + ((cost o.p.name).allMana.generic + (cost o.p.name).allMana.snowS) = (c.pools.getD pl {}).total := by
  refine ⟨?_, (cast_ok cost sorc m c pl i o p' hh hf ht hp).2.2.1⟩
  unfold Gm.cast; rw [if_neg (by simp [hh]), findCast_of_hand _ _ _ _ hf]; simp only
  rw [if_neg (by simp [ht]), spellPay_findHand _ _ _ _ _ hf, hp]

/-- THEOREM (118.3c): paying a cast's cost activates no mana ability: the cast move changes the board
only by moving the card to the stack (no permanent is tapped for mana), paying from the pool alone -/
theorem cast_no_forced_mana (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) :
    (Gm.cast cost sorc m c pl i).ps.s.g = c.ps.s.g ∨
    ∃ o remaining, findCast c.ps.s.g pl i = some o ∧
      spellPay c pl i o (cost o.p.name) = some remaining ∧
      (Gm.cast cost sorc m c pl i).ps.s.g =
        recordCastColors c.ps.s.g (castPaymentColors c.ps.s.g (c.pools.getD pl {}) remaining)
          (toStack c.ps.s.g o (some pl)) := by
  unfold Gm.cast; split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · rename_i o ho; split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · rename_i remaining paid
          exact Or.inr ⟨o, remaining, ho, paid, rfl⟩

/-- THEOREM (605.5): an activated ability that is not a mana ability does not resolve at once: the
activation move either does nothing or puts the ability on the stack; a mana move never touches it -/
theorem nonmana_uses_stack (R : Rules) (c : CS) (pl src k : Nat) (cs : List Nat) (paying : Bool) :
    (Move.apply R (.act pl src k cs) c = c ∨
      (Move.apply R (.act pl src k cs) c).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack) ∧
    (Move.apply R (.mana pl src k paying) c).ps.s.stack = c.ps.s.stack :=
  ⟨act_one _ _ c pl src k cs, (ManaTrigLoop.mana_trig_no_stack R c pl src k paying).1⟩

/-! ## witnesses: the hypotheses hold in a concrete state where mana is tracked (seat 0 controls an
untapped land with "{T}: add {G}", holds priority, pool {G}{G}) -/

def wLand : GO := { zone := .battlefield, p := { id := 7, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 1 } }
def wCS : CS := { ps := { s := { g := { objs := [wLand], pls := [] } }, active := 0, holder := 0, passes := 0 }, pools := [{ g := 2 }] }
def wR (R0 : Rules) : Rules := { R0 with mab := fun _ => [{ tapC := true, out := { g := 1 } }] }

example (R0 : Rules) : ∃ o a, findBf wCS.ps.s.g 7 = some o ∧ o.p.ctrl = 0 ∧
    (abNow (wR R0).mab wCS.ps.s.g o.p)[0]? = some a ∧ a.tapC = true ∧ tapOK o = true ∧ 0 < wCS.pools.length :=
  ⟨wLand, { tapC := true, out := { g := 1 } }, rfl, rfl, by simp only [wR]; rw [Gm.abNow_l1 _ _ _ (by rfl) (by rfl) (by rfl) (fun t ht => absurd ht (by rw [show rowsT wCS.ps.s.g = [] from rfl]; simp))]; rfl, rfl, by decide, by decide⟩

example : findCast wCS.ps.s.g 0 7 = none ∧ payS wCS 0 { colored := { u := 1 }, generic := 0 } = none := by
  refine ⟨?_, by decide⟩; simp [findCast, findHand, wCS, wLand, findFree, freeFor, findLast, lastFor, findGyc, gycFor, preparedFor, objById,
    PrepareOne.controllerOf, GO.prepareSource]

end CR.CovR113

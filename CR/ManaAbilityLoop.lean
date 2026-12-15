import CR.GameActivate
import CR.ManaCast
/-!
# 605.3 activated mana abilities on the loop (R24)

`activateMana` is the loop's mana ability (GameActivate). Facts over all states and all abilities:
* 605.3a  activated only with priority or while a mana payment is asked for (`paying`):
          neither = nothing happens (mana_needs_window)
* 605.3b  no stack entry, priority unchanged (GameActivate.mana_no_stack), so it can't be
          responded to
* 605.3c  activation and resolution are ONE step of the loop: the mana is in the pool at once
          (mana_resolves), so there is no moment at which the same activation is "begun but not
          resolved" and could be started again
* 605.3b  the window state (board, triggers) changes only by the {T} cost: no event other than
          the tap (mana_board)
Not modelled (GAPS 325): triggered mana abilities (605.1b/605.4a) resolving right after the mana
ability that triggered them.
-/
namespace CR.ManaAbilityLoop
open CR CR.Gm

/-- Compile the production symbols in a mana ability's card data. A
hybrid entry carries the player's choice of which half to produce. -/
def symbolAbility (tapCost : Bool) (symbols : List (Bool × ManaAdd.Sym)) : MAb :=
  let pool := symbols.foldl (fun p (first, symbol) => ManaAdd.add p first symbol) ManaAdd.empty
  { tapC := tapCost, out := ManaCast.toMana pool }

theorem symbolAbility_generic (tapCost first : Bool) (n : Nat) :
    (symbolAbility tapCost [(first, .generic n)]).out = { c := n } := by
  simp [symbolAbility, ManaCast.toMana, ManaAdd.add, ManaAdd.addT, ManaAdd.empty]

theorem symbolAbility_snow (tapCost first : Bool) :
    (symbolAbility tapCost [(first, .snow)]).out = { c := 1 } := rfl

theorem symbolAbility_phyrexian (tapCost first : Bool) (m : ManaAdd.MT) :
    (symbolAbility tapCost [(first, .phyrexian m)]).out =
      (symbolAbility tapCost [(first, .typed m)]).out := rfl

theorem symbolAbility_hybrid (tapCost first : Bool) (m n : ManaAdd.MT) :
    (symbolAbility tapCost [(first, .hybrid m n)]).out =
      (symbolAbility tapCost [(first, .typed (if first then m else n))]).out := rfl

theorem symbolAbility_twobrid (tapCost first : Bool) (n : Nat) (m : ManaAdd.MT) :
    (symbolAbility tapCost [(first, .twobrid n m)]).out =
      (symbolAbility tapCost [(first, if first then .generic n else .typed m)]).out := by
  cases first <;> rfl

/-- 605.3a: no priority and no payment asked for: nothing -/
theorem mana_needs_window (mab) (c : CS) (pl src k : Nat) (h : seatAllowed c.ps.s.g c.ps.holder pl = false) :
    activateMana mab false c pl src k = c := by
  unfold activateMana; simp [h]

/-- 605.3b/605.3c: activated = resolved: the pool holds the mana right away -/
theorem mana_resolves (mab) (paying : Bool) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (mab o)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false) :
    (activateMana mab paying c pl src k).pools = c.pools.set pl ((c.pools.getD pl {}).add a.out) := by
  unfold activateMana; rw [if_neg (by rcases hw with h | h <;> simp [h])]; rw [hf]; simp only [hc, ne_eq, not_true_eq_false, if_false]
  rw [ha]; simp [ht, free]

/-- 605.3b: the board changes only by tapping the source for a {T} cost; nothing else -/
theorem mana_board (mab) (paying : Bool) (c : CS) (pl src k : Nat) :
    (activateMana mab paying c pl src k).ps.s.g.objs = c.ps.s.g.objs ∨
    (activateMana mab paying c pl src k).ps.s.g.objs = (setTap c.ps.s.g src true).objs := by
  unfold activateMana; split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · dsimp only; split
            · exact Or.inr rfl
            · exact Or.inl rfl

/-- 605.3b: the rest of the window (stack, pending triggers, logs) is untouched -/
theorem mana_window (mab) (paying : Bool) (c : CS) (pl src k : Nat) :
    (activateMana mab paying c pl src k).ps.s.stack = c.ps.s.stack ∧
    (activateMana mab paying c pl src k).ps.s.pend = c.ps.s.pend ∧
    (activateMana mab paying c pl src k).ps.s.plog = c.ps.s.plog := by
  unfold activateMana; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩

end CR.ManaAbilityLoop

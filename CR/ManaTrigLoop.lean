import CR.ManaAbilityLoop
import CR.GameValidP3
/-!
# 605.1b/605.4a triggered mana abilities on the loop (R30, GAPS 325)

R30 hub: `Rules.mtrig g o a` is the mana added by the triggered mana abilities in force that trigger
on activating mana ability a of o ("whenever you tap a land for mana, add one additional mana of
any type that land produced"). 605.4a: they don't use the stack and resolve right after the mana
ability; the loop's mana move (`Move.apply (.mana ..)`) activates the ability as `mTrig`: its
output plus that mana, in the same step.
* mana_trig_pool: the pool gets the ability's mana plus the triggered mana, at once (605.3b + 605.4a)
* mana_trig_none: with no triggered mana ability in force, exactly the old mana ability
* mana_trig_board: the board changes only by the {T} of the source (no stack entry, no pending trigger)
* mana_trig_no_stack: the stack and the pending-trigger list are untouched (605.4a "don't use the stack")
Not modelled: 107.4h a triggered mana ability's mana counts as snow by its own source, while the
loop records it with the activated ability's source (GAPS 325 rest).
-/
namespace CR.ManaTrigLoop
open CR CR.Gm CR.GameValid

theorem mTrig_out (R : Rules) (g : Game) (o : GO) (a : MAb) : (mTrig R g o a).out =
    (replaceManaProduction R g o a).out.add (R.mtrig g o (replaceManaProduction R g o a)) := rfl
theorem mTrig_tap (R : Rules) (g : Game) (o : GO) (a : MAb) : (mTrig R g o a).tapC = a.tapC := rfl

/-- The card data records the printed target and loyalty conditions,
and supplies a production ability when it can add mana in some state. -/
structure ManaActivationSpec where
  targets : Nat
  loyalty : Option Int := none
  produces : Option MAb

def isManaActivation (spec : ManaActivationSpec) : Bool :=
  spec.targets == 0 && spec.loyalty.isNone && spec.produces.isSome

def classifiedManaActivations (specs : List ManaActivationSpec) : List MAb :=
  specs.filterMap fun spec => if isManaActivation spec then spec.produces else none

/-- The ordinary mana move reads the classified slots after any
preexisting mana abilities. -/
def withClassifiedManaActivations (R : Rules) (printed : Nat → List ManaActivationSpec) : Rules :=
  { R with mab := fun name => R.mab name ++ classifiedManaActivations (printed name) }

theorem manaActivation_classification (spec : ManaActivationSpec) :
    isManaActivation spec = true ↔
      spec.targets = 0 ∧ spec.loyalty = none ∧ spec.produces.isSome = true := by
  simp [isManaActivation, and_assoc]

/-- The normal ability table retains an ability that can add mana
even when its current production is zero. Targeted and loyalty
abilities are excluded even when their current output is positive. -/
theorem classified_activation_slots (R : Rules) (name : Nat) :
    let zero : MAb := { tapC := false, out := {} }
    let adds : MAb := { out := { g := 1 } }
    let specs : List ManaActivationSpec := [
      { targets := 0, produces := some zero },
      { targets := 1, produces := some adds },
      { targets := 0, loyalty := some 0, produces := some adds },
      { targets := 0, produces := none }]
    (withClassifiedManaActivations R (fun _ => specs)).mab name = R.mab name ++ [zero] := rfl

/-- What kind of event the triggered ability watches. -/
inductive ManaTriggerEvent where
  | activation | resolution | addedToPool | other
  deriving DecidableEq

structure ManaTriggerSpec where
  watches : ManaTriggerEvent
  targets : Nat
  firesFor : Game → GO → MAb → Bool
  produces : Option (Game → GO → MAb → Mana)

/-- Classification depends on the ability's capability to produce mana,
even in a state where its output would be zero. -/
def isManaTrigger (trigger : ManaTriggerSpec) : Bool :=
  trigger.targets == 0 && trigger.watches != .other && trigger.produces.isSome

def manaTriggerOutput (trigger : ManaTriggerSpec) (g : Game) (source : GO) (ability : MAb) : Mana :=
  if isManaTrigger trigger && trigger.firesFor g source ability &&
      (trigger.watches != .addedToPool || ability.out.total != 0) then
    (trigger.produces.map (fun produce => produce g source ability)).getD {}
  else {}

def withClassifiedManaTriggers (R : Rules) (active : Game → List ManaTriggerSpec) : Rules :=
  { R with mtrig := fun g source ability =>
    let add := fun mana trigger => Mana.add mana (manaTriggerOutput trigger g source ability)
    (active g).foldl add (R.mtrig g source ability) }

theorem manaTrigger_classification (trigger : ManaTriggerSpec) :
    isManaTrigger trigger = true ↔
      trigger.targets = 0 ∧ trigger.watches ≠ .other ∧ trigger.produces.isSome = true := by
  simp [isManaTrigger, and_assoc]

theorem targeted_trigger_waits (trigger : ManaTriggerSpec) (g : Game) (source : GO) (ability : MAb)
    (targets : trigger.targets ≠ 0) :
    manaTriggerOutput trigger g source ability = {} := by
  simp [manaTriggerOutput, isManaTrigger, targets]

theorem no_mana_added_trigger (trigger : ManaTriggerSpec) (g : Game) (source : GO) (ability : MAb)
    (kind : trigger.watches = .addedToPool) (zero : ability.out.total = 0) :
    manaTriggerOutput trigger g source ability = {} := by
  simp [manaTriggerOutput, kind, zero]

/-- THEOREM (605.3b, 605.4a): the pool holds the ability's mana plus the triggered mana right away -/
theorem mana_trig_pool (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false) :
    (Move.apply R (.mana pl src k paying) c).pools =
      c.pools.set pl ((c.pools.getD pl {}).add (mTrig R c.ps.s.g o a).out) := by
  show (activateMana _ paying c pl src k).pools = _
  exact ManaAbilityLoop.mana_resolves _ paying c pl src k o (mTrig R c.ps.s.g o a) hw hf hc
    (by simp [ha, allowed]) (by simpa [mTrig_tap] using ht) free

/-- The normal mana move accepts card-data symbols compiled by
`symbolAbility`, with the same trigger and payment handling as other abilities. -/
theorem mana_symbols_pool (R : Rules) (c : CS) (pl src k : Nat) (paying tapCost : Bool)
    (symbols : List (Bool × ManaAdd.Sym)) (o : GO)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some (ManaAbilityLoop.symbolAbility tapCost symbols))
    (ht : (tapCost && !tapOK o) = false) (free : detained c.ps.s.g src = false) :
    let a := ManaAbilityLoop.symbolAbility tapCost symbols
    (Move.apply R (.mana pl src k paying) c).pools =
      c.pools.set pl ((c.pools.getD pl {}).add (mTrig R c.ps.s.g o a).out) :=
  mana_trig_pool R c pl src k paying o _ hw hf hc allowed ha ht free

/-- 106.12b: the pool receives the replacement mana, and any triggered
mana abilities receive the replacement result as their input. -/
theorem mana_tap_replacement (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO) (a : MAb)
    (hw : c.ps.holder = pl ∨ paying = true) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (allowed : R.manaAllowed c.ps.s.g o k = true)
    (ha : (abNow R.mab c.ps.s.g o.p)[k]? = some a) (hTap : a.tapC = true) (ht : tapOK o = true) (free : detained c.ps.s.g src = false) :
    let replacement := R.manaReplacement c.ps.s.g o a
    (Move.apply R (.mana pl src k paying) c).pools =
      c.pools.set pl ((c.pools.getD pl {}).add
        (replacement.add (R.mtrig c.ps.s.g o { a with out := replacement }))) := by
  simpa [mTrig, replaceManaProduction, hTap] using
    mana_trig_pool R c pl src k paying o a hw hf hc allowed ha (by simp [ht]) free

/-- with no triggered mana abilities in force (mtrig = nothing), the mana ability alone -/
theorem mana_trig_none (a : MAb) : a.out.add ({} : Mana) = a.out := by
  cases a with | mk t out delayed => cases out; simp [Mana.add]

/-- THEOREM (605.4a): the board changes only by the source's {T} -/
theorem mana_trig_board (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) :
    (Move.apply R (.mana pl src k paying) c).ps.s.g.objs = c.ps.s.g.objs ∨
    (Move.apply R (.mana pl src k paying) c).ps.s.g.objs = (setTap c.ps.s.g src true).objs :=
  ManaAbilityLoop.mana_board _ paying c pl src k

/-- THEOREM (605.4a): no stack entry and no pending trigger: the triggered mana ability resolved at once -/
theorem mana_trig_no_stack (R : Rules) (c : CS) (pl src k : Nat) (paying : Bool) :
    (Move.apply R (.mana pl src k paying) c).ps.s.stack = c.ps.s.stack ∧
    (Move.apply R (.mana pl src k paying) c).ps.s.pend = c.ps.s.pend := by
  have := ManaAbilityLoop.mana_window (fun o =>
    if R.manaAllowed c.ps.s.g o k then (abNow R.mab c.ps.s.g o.p).map (mTrig R c.ps.s.g o) else [])
    paying c pl src k
  exact ⟨this.1, this.2.1⟩

end CR.ManaTrigLoop

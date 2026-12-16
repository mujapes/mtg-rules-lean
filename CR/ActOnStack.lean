import CR.GameValidP3
/-!
# 602.2a and 602.5e on the loop's activations (R35)

* 602.2a "[The ability] is created on the stack as an object that's not a card. It becomes the topmost
  object on the stack." The loop's activation (GameActivate.activate, from the battlefield or from a
  hand) either changes nothing (an illegal or unpaid activation, 734) or puts exactly the entry
  (source, 2k+1) on top of the stack it found, keeping that stack below.
* 602.5e "Activated abilities that read 'Activate only as an instant' mean the player must follow the
  timing rules for casting an instant spell": an ability with neither the sorcery restriction nor a
  loyalty cost passes the activation timing check in every phase and with any stack.
-/
namespace CR.ActOnStack
open CR CR.Gm CR.GameValid

/-- 602.1c: the ordinary activation input inspects only its activated
ability table. A battlefield source or an eligible off-battlefield
source with no entry at the proposed index cannot start an activation. -/
theorem activation_requires_slot (abil : GO → List Ab) (main : Bool) (c : CS)
    (player source slot : Nat) (objects : List Nat)
    (battlefield : ∀ o, findBf c.ps.s.g source = some o → (abil o)[slot]? = none)
    (other : ∀ o, findHG c.ps.s.g player source = some o → (abil o)[slot]? = none) :
    activate abil main c player source slot objects = c := by
  unfold activate
  split
  · rfl
  · cases found : findBf c.ps.s.g source with
    | none =>
      unfold handAct
      cases hand : findHG c.ps.s.g player source with
      | none => rfl
      | some o => simp [other o hand]
    | some o => simp [actBf, battlefield o found]

/-- The immediate mana path likewise requires a slot in its own
activated mana ability table. -/
theorem mana_activation_requires_slot (abilities : GO → List MAb) (paying : Bool) (c : CS)
    (player source slot : Nat)
    (missing : ∀ o, findBf c.ps.s.g source = some o → (abilities o)[slot]? = none) :
    activateMana abilities paying c player source slot = c := by
  unfold activateMana
  split
  · rfl
  · cases found : findBf c.ps.s.g source with
    | none => rfl
    | some o => simp [missing o found]

/-- THEOREM (602.2a): an activation leaves the stack as it was or puts its entry on top of it -/
theorem act_top (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat) (cs : List Nat) :
    (activate abil m c pl src k cs).ps.s.stack = c.ps.s.stack ∨
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack := by
  unfold activate actBf
  by_cases h1 : seatAllowed c.ps.s.g c.ps.holder pl = false
  · rw [if_pos h1]; exact Or.inl rfl
  rw [if_neg h1]
  cases findBf c.ps.s.g src with
  | none =>
    rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl
  | some o =>
    dsimp only
    by_cases h2 : o.p.ctrl ≠ pl
    · rw [if_pos h2]; exact Or.inl rfl
    rw [if_neg h2]
    cases (abil o)[k]? with
    | none => exact Or.inl rfl
    | some a =>
      dsimp only
      split; · exact Or.inl rfl
      split; · exact Or.inl rfl
      cases payS c pl (battlefieldActivationCost c.ps.s pl src k a) with
      | none => exact Or.inl rfl
      | some p' =>
        dsimp only
        cases payCtrs c.ps.s.g pl a.ctrC with
        | none => exact Or.inl rfl
        | some g0 => exact Or.inr rfl

/-- THEOREM (602.2a): whatever an activation does, the stack it found is still there below -/
theorem act_keeps_below (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat) (cs : List Nat) :
    ∃ l, (activate abil m c pl src k cs).ps.s.stack = l ++ c.ps.s.stack ∧ l.length ≤ 1 := by
  rcases act_top abil m c pl src k cs with e | e
  · exact ⟨[], by rw [e]; rfl, by simp⟩
  · exact ⟨[(src, 2 * k + 1)], by rw [e]; rfl, by simp⟩

/-- 117.3c: paying and announcing an activated ability keeps the priority holder. -/
theorem act_keeps_priority (abil : GO → List Ab) (main : Bool) (c : CS)
    (player source slot : Nat) (costObjects : List Nat) :
    (activate abil main c player source slot costObjects).ps.holder = c.ps.holder := by
  apply activate_ind abil main c player source slot costObjects (fun next => next.ps.holder = c.ps.holder)
  · rfl
  · rcases handAct_cases abil main c player source slot with unchanged | ⟨_, _, changed⟩
    · rw [unchanged]
    · rw [changed]
  · intro _ _ _ _
    rfl

/-- THEOREM (602.5e): an ability without the sorcery restriction and without a loyalty cost meets the
activation timing check at instant speed: any phase, either player's turn, any stack -/
theorem instant_timing (a : Ab) (m own empty : Bool) (hs : a.sorc = false) (hl : a.loy = none) :
    mayCast (a.sorc || a.loy.isSome) m own empty = true := by
  simp [mayCast, hs, hl]

/-- A resolved effect can register payment terms for subsequent
activations without changing an ability that is already on the stack. -/
def activationManaEffect (source slot payer : Option Nat) (terms : ActivationManaTerms)
    (untilCleanup : Bool) : EffI :=
  .book (fun g => installActivationManaTerms g source slot payer terms
    (if untilCleanup then some g.cleanups else none))
    (fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩)

private def activationManaExample (pool : Mana) : CS :=
  let card : SB.Perm :=
    { id := 1, ctrl := 0, name := 15, tough := 0, damage := 0, dt := false, legend := false }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [{ zone := .battlefield, p := card }]
      pls := [player], fresh := 2, evs := [.zone 0 1 .hand .battlefield] }
  let effect := activationManaEffect (some 1) (some 0) (some 0) ⟨3, 1, true⟩ false
  { ps := { s := { g := effect.run g }, active := 0, holder := 0, passes := 0 }, pools := [pool] }

private def activationManaAbility : Ab :=
  { mana := ⟨{ u := 1 }, 1, 0, {}⟩, pup := some ⟨{}, 2, 0, {}⟩ }

theorem activation_payment_uses_adjusted_total :
    let ability := fun (_ : GO) => [activationManaAbility]
    let short := activationManaExample { r := 1 }
    let exactPool := activationManaExample { r := 2 }
    let refused := activate ability true short 0 1 0
    let paid := activate ability true exactPool 0 1 0
    refused.ps.s.stack = [] ∧ refused.pools = [{ r := 1 }] ∧
      paid.ps.s.stack = [(1, 1)] ∧ paid.pools = [{}] := by
  decide

end CR.ActOnStack

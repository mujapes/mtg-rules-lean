import CR.Zones
/-!
# 122.1c shield, 122.1d stun, 122.1h finality counters

Each of these kinds creates ONE replacement (or prevention) effect per permanent however many
counters there are; each use of the shield/stun effect removes ONE counter.

* 122.1d stun:     "If a permanent with a stun counter on it would become untapped, instead remove
                   a stun counter from it." Only a tapped permanent can become untapped (701.26b).
* 122.1c shield:   "If this permanent would be destroyed as the result of an effect, instead remove
                   a shield counter from it" and "If damage would be dealt to this permanent,
                   prevent that damage and remove a shield counter from it."
* 122.1h finality: "If this permanent would be put into a graveyard from the battlefield, exile it
                   instead."

None of the three is an ability of the permanent (rulings: "shield counters are not keyword
counters. If a permanent with a shield counter loses its abilities, the shield counter will still
protect it"; same for finality), so nothing here reads the permanent's abilities.
Holes filled from rulings (HOLES-FILLED 62): destruction by state-based actions and sacrifice are
not stopped by a shield counter; unpreventable damage is dealt AND a shield counter is removed
(615.12 additional effect); finality: any permanent, any number of counters = one, the permanent
still counts as destroyed.
-/
namespace CR.CtrGuard

structure P where
  tapped : Bool := false
  damage : Nat := 0
  stun : Nat := 0
  shield : Nat := 0
  finality : Nat := 0
  abilities : Bool := true   -- false = "loses all abilities" (613.1f); read by no rule below

/-! ## 122.1d stun -/

/-- the permanent would become untapped (untap step, effect, or cost) -/
def untap (p : P) : P :=
  if p.tapped then
    if 0 < p.stun then { p with stun := p.stun - 1 } else { p with tapped := false }
  else p

/-- with a stun counter it stays tapped and loses exactly one counter, however many it has -/
theorem stun_stays (p : P) (ht : p.tapped = true) (hs : 0 < p.stun) :
    (untap p).tapped = true ∧ (untap p).stun = p.stun - 1 := by
  simp [untap, ht, hs]

theorem no_stun_untaps (p : P) (hs : p.stun = 0) : (untap p).tapped = false := by
  unfold untap
  cases ht : p.tapped <;> simp [hs, ht]

/-- an untapped permanent cannot become untapped (701.26b): no counter is removed -/
theorem untapped_keeps_counters (p : P) (ht : p.tapped = false) : untap p = p := by
  simp [untap, ht]

/-- k untap events in a row -/
def untapN : Nat → P → P
  | 0, p => p
  | k + 1, p => untapN k (untap p)

/-- n stun counters absorb n untap events ... -/
theorem stun_absorbs (k : Nat) (p : P) (ht : p.tapped = true) (hk : k ≤ p.stun) :
    (untapN k p).tapped = true ∧ (untapN k p).stun = p.stun - k := by
  induction k generalizing p with
  | zero => simp [untapN, ht]
  | succ k ih =>
    have h := stun_stays p ht (by omega)
    obtain ⟨h1, h2⟩ := h
    obtain ⟨t1, t2⟩ := ih (untap p) h1 (by omega)
    refine ⟨t1, ?_⟩
    show (untapN k (untap p)).stun = _
    omega

/-- ... and the next one untaps it -/
theorem stun_then_free (p : P) (ht : p.tapped = true) : (untapN (p.stun + 1) p).tapped = false := by
  have h := stun_absorbs p.stun p ht (Nat.le_refl _)
  have e : ∀ k q, untapN (k + 1) q = untap (untapN k q) := by
    intro k
    induction k with
    | zero => intro q; rfl
    | succ k ih => intro q; simp only [untapN] at *; exact ih (untap q)
  rw [e]
  exact no_stun_untaps _ (by omega)

/-- not an ability: losing all abilities changes nothing -/
theorem stun_no_ability (p : P) (b : Bool) :
    untap { p with abilities := b } = { untap p with abilities := b } :=
by simp only [untap]; split <;> (try split) <;> rfl

/-! ## 122.1c shield -/

/-- why the permanent would be destroyed or leave -/
inductive Cause where
  | effect      -- "destroy" by a resolving spell or ability
  | sba         -- 704.5g/h lethal damage, deathtouch damage: destroyed by a state-based action
  | sacrifice   -- 701.21: not destruction at all
deriving DecidableEq, Repr

/-- the permanent after the event, and whether it left the battlefield -/
def destroy (c : Cause) (p : P) : P × Bool :=
  if c = .effect ∧ 0 < p.shield then ({ p with shield := p.shield - 1 }, false) else (p, true)

/-- an effect's destruction is replaced: it stays, one counter fewer -/
theorem shield_saves (p : P) (hs : 0 < p.shield) :
    destroy .effect p = ({ p with shield := p.shield - 1 }, false) := by
  simp [destroy, hs]

/-- rulings: state-based destruction and sacrifice are not stopped, and use no counter -/
theorem shield_not_sba (p : P) : destroy .sba p = (p, true) := by simp [destroy]

theorem shield_not_sacrifice (p : P) : destroy .sacrifice p = (p, true) := by simp [destroy]

theorem no_shield_destroyed (c : Cause) (p : P) (hs : p.shield = 0) : destroy c p = (p, true) := by
  simp [destroy, hs]

/-- ruling "isn't the same as regenerating": the saved permanent is not tapped and keeps its damage -/
theorem shield_not_regen (c : Cause) (p : P) :
    (destroy c p).1.tapped = p.tapped ∧ (destroy c p).1.damage = p.damage := by
  unfold destroy; split <;> simp

/-- damage n would be dealt to it; prev = false: the damage can't be prevented (615.12) -/
def damage (prev : Bool) (n : Nat) (p : P) : P :=
  if n = 0 then p                                              -- 120.8: no damage event at all
  else if 0 < p.shield then
    { p with shield := p.shield - 1, damage := if prev then p.damage else p.damage + n }
  else { p with damage := p.damage + n }

/-- all the damage of the event is prevented for one counter, whatever its amount -/
theorem shield_prevents (n : Nat) (p : P) (hn : 0 < n) (hs : 0 < p.shield) :
    (damage true n p).damage = p.damage ∧ (damage true n p).shield = p.shield - 1 := by
  have : n ≠ 0 := by omega
  simp [damage, this, hs]

/-- ruling + 615.12: unpreventable damage is dealt and a shield counter is still removed -/
theorem shield_unpreventable (n : Nat) (p : P) (hn : 0 < n) (hs : 0 < p.shield) :
    (damage false n p).damage = p.damage + n ∧ (damage false n p).shield = p.shield - 1 := by
  have : n ≠ 0 := by omega
  simp [damage, this, hs]

/-- 120.8: 0 damage is not dealt, so nothing is prevented and no counter is removed -/
theorem shield_zero_damage (prev : Bool) (p : P) : damage prev 0 p = p := by simp [damage]

theorem no_shield_damage (prev : Bool) (n : Nat) (p : P) (hs : p.shield = 0) :
    (damage prev n p).damage = p.damage + n := by
  unfold damage
  split
  · next h => simp [h]
  · simp [hs]

/-- damage never adds a shield counter and never removes more than one -/
theorem shield_one_per_event (prev : Bool) (n : Nat) (p : P) :
    (damage prev n p).shield ≤ p.shield ∧ p.shield ≤ (damage prev n p).shield + 1 := by
  unfold damage
  split
  · omega
  · split
    · simp only; omega
    · simp only; omega

/-- not an ability -/
theorem shield_no_ability (c : Cause) (p : P) (b : Bool) :
    (destroy c { p with abilities := b }).2 = (destroy c p).2 :=
by simp only [destroy]; split <;> rfl

/-! ## 122.1h finality -/

/-- where a permanent leaving `src` for `to` really goes -/
def dest (p : P) (src to : Zone) : Zone :=
  if src = .battlefield ∧ to = .graveyard ∧ 0 < p.finality then .exile else to

theorem finality_exiles (p : P) (h : 0 < p.finality) : dest p .battlefield .graveyard = .exile := by
  simp [dest, h]

/-- ruling: "Multiple finality counters on a single permanent are redundant." -/
theorem finality_redundant (p : P) (n : Nat) (h : 0 < p.finality) (hn : 0 < n) (src to : Zone) :
    dest { p with finality := n } src to = dest p src to := by
  simp [dest, h, hn]

/-- ruling: any other destination is reached normally (hand, library, exile, ...) -/
theorem finality_other_zone (p : P) (src to : Zone) (h : to ≠ .graveyard) : dest p src to = to := by
  simp [dest, h]

/-- only a move from the battlefield is replaced (a card discarded or milled is not a permanent) -/
theorem finality_only_battlefield (p : P) (src to : Zone) (h : src ≠ .battlefield) :
    dest p src to = to := by
  simp [dest, h]

theorem no_finality (p : P) (src to : Zone) (h : p.finality = 0) : dest p src to = to := by
  simp [dest, h]

/-- the result is never the graveyard when the rule applies, and is always `to` or exile -/
theorem dest_cases (p : P) (src to : Zone) : dest p src to = to ∨ dest p src to = .exile := by
  unfold dest; split <;> simp

/-- a destroyed permanent with a finality counter: it IS destroyed (ruling: "it still counts as
being destroyed"), it just ends up in exile; with a shield counter as well the shield is used
first and the finality counter does nothing yet -/
def destroyTo (c : Cause) (p : P) : P × Option Zone :=
  let r := destroy c p
  (r.1, if r.2 then some (dest p .battlefield .graveyard) else none)

theorem finality_still_destroyed (c : Cause) (p : P) (hs : p.shield = 0) (hf : 0 < p.finality) :
    destroyTo c p = (p, some .exile) := by
  simp [destroyTo, destroy, dest, hs, hf]

theorem shield_before_finality (p : P) (hs : 0 < p.shield) :
    (destroyTo .effect p).2 = none ∧ (destroyTo .effect p).1.finality = p.finality := by
  simp [destroyTo, destroy, hs]

end CR.CtrGuard

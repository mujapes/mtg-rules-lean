import CR.CombatKw
import CR.CostCompose
import CR.CastCostVariants
import CR.KwStatus
import CR.KwRequested
import CR.SpeedNull
/-!
# R98 BK: keyword rules by mechanism, as general theorems on the machine's own functions

Grouped by kind of keyword ability (KwKinds.Kind plus the cost / status mechanisms):
* combat restriction / evasion (static): banding, trample, landwalk, vigilance (CombatKw);
* additional / optional costs and their linked parts: kicker, teamwork, entwine, escalate, offering,
  emerge, devour, improvise, undaunted, conspire (CostCompose, CastCostVariants, Undaunted, KwRequested);
* statuses that end for good: suspended, bestowed, mutating, soulbond pairs, crew (KwStatus);
* player values: speed (SpeedNull).
One theorem per rule; each is quantified over all inputs of the mechanism.
-/
namespace CR.KwR98a
open CR CR.Gm CR.CombatKw CR.CostCompose CR.CastCostVariants CR.KwStatus CR.KwRequested

/-- helper (definitional, no rule credit): a creature taps on attacking exactly when it lacks vigilance -/
theorem vigilance_taps_iff (v : Bool) : tapsOnAttack v = false ↔ v = true := by
  cases v <;> simp [tapsOnAttack]

/-- helper (definitional, no rule credit): a band is legal exactly when every member attacks the band's one defender -/
theorem band_ok_iff (dfd : Nat → Nat) (b : Band) :
    bandOK dfd b = true ↔ ∀ m ∈ b.members, dfd m = b.defender := by
  simp [bandOK]

/-- helper (definitional, no rule credit): a band lasts for the rest of combat: after any sequence of removals it still
attacks its one defender, its members are among the announced ones, and it stays legal -/
theorem band_lasts (dfd : Nat → Nat) (ms : List Nat) : ∀ b : Band,
    (ms.foldl removeFrom b).defender = b.defender ∧
    (∀ x ∈ (ms.foldl removeFrom b).members, x ∈ b.members) ∧
    (bandOK dfd b = true → bandOK dfd (ms.foldl removeFrom b) = true) := by
  induction ms with
  | nil => intro b; simp
  | cons m ms ih =>
    intro b
    obtain ⟨h1, h2, h3⟩ := ih (removeFrom b m)
    refine ⟨h1.trans rfl, fun x hx => ?_, fun hb => h3 ?_⟩
    · have := h2 x hx; simp [removeFrom] at this; exact this.1
    · simp only [bandOK, removeFrom, List.all_eq_true, List.mem_filter] at hb ⊢
      intro x hx; exact hb x hx.1

/-- helper (definitional, no rule credit): a creature removed from combat leaves its band; no other member does -/
theorem removed_iff (b : Band) (m x : Nat) : x ∈ (removeFrom b m).members ↔ x ∈ b.members ∧ x ≠ m := by
  simp [removeFrom]

/-- helper (definitional, no rule credit): a band is blocked exactly when some member is -/
theorem band_blocked_iff (blocked : Nat → Bool) (b : Band) :
    bandBlocked blocked b = true ↔ ∃ m ∈ b.members, blocked m = true := by
  simp [bandBlocked]

/-- helper (definitional, no rule credit): a blocked trampler with no blockers left assigns all its damage on, and it
assigns everything on only if its blockers need nothing -/
theorem trample_all_iff (p : Nat) (bl : List Nat) : trampleToPlayer p bl = p ↔ p = 0 ∨ bl.sum = 0 := by
  simp only [trampleToPlayer]; omega

/-- helper (definitional, no rule credit): without trample over planeswalkers nothing goes past an attacked planeswalker;
with it, exactly the excess does -/
theorem past_walker_iff (o : Bool) (e : Nat) : pastWalker o e = (if o then e else 0) ∧
    (pastWalker o e = 0 ↔ o = false ∨ e = 0) := by
  cases o <;> simp [pastWalker]

/-- helper (definitional, no rule credit): landwalk instances do not cancel: evasion holds iff any one instance applies -/
theorem walk_iff (is : List (Nat → Bool)) (d : Nat) :
    walkUnblockable is d = true ↔ ∃ w ∈ is, w d = true := by
  simp [walkUnblockable]

/-- helper (definitional, no rule credit): a second instance of the same landwalk changes nothing -/
theorem walk_redundant (is : List (Nat → Bool)) (w : Nat → Bool) (hw : w ∈ is) (d : Nat) :
    walkUnblockable (w :: is) d = walkUnblockable is d := by
  cases h : w d <;> simp [walkUnblockable, h]
  exact ⟨w, hw, h⟩

/-- helper (definitional, no rule credit): entwine gives all modes exactly when paid (or when all = printed) -/
theorem entwine_iff (p : Bool) (a q : Nat) : entwineModes p a q = a ↔ p = true ∨ a = q := by
  cases p <;> simp [entwineModes, eq_comm]

/-- helper (definitional, no rule credit): each further mode chosen adds exactly one escalate cost -/
theorem escalate_add (c m k : Nat) (h : 1 ≤ m) : escalate c (m + k) = escalate c m + c * k := by
  simp only [escalate]
  rw [show m + k - 1 = (m - 1) + k by omega, Nat.mul_add]

/-- helper (definitional, no rule credit): a kicker-linked ability sees its own kicker cost paid exactly when it was -/
theorem kicked_with_iff (paid : List Nat) (i : Nat) : kickedWith paid i = true ↔ i ∈ paid := by
  simp [kickedWith]

/-- helper (definitional, no rule credit): a kicked-only part of an unkicked spell does nothing, at every position -/
theorem kicked_part_off (l : List (Bool × Bool)) (i : Nat) (x : Bool) (h : l[i]? = some (true, x)) :
    (partsDone false l)[i]? = some false := by
  simp [partsDone, h]

/-- helper (definitional, no rule credit): parts not gated on teamwork happen (if legal) whether or not teamwork was used -/
theorem ungated_part (k : Bool) (l : List (Bool × Bool)) (i : Nat) (x : Bool) (h : l[i]? = some (false, x)) :
    (partsDone k l)[i]? = some x := by
  simp [partsDone, h]

/-- helper (definitional, no rule credit): offering reduces only when exactly one permanent was sacrificed -/
theorem offering_needs_one (f : GO → Nat) (g : Game) (ids : List Nat) (h : ids.length ≠ 1) :
    reduceBy f g ids = 0 := by
  unfold reduceBy; split
  · simp at h
  · rfl

/-- helper (definitional, no rule credit): emerge from [quality] sacrifices exactly one permanent of that quality the caster controls -/
theorem emerge_from (q : GO → Bool) (g : Game) (pl : Nat) (ids : List Nat) (h : oneWith q g pl ids = true) :
    ∃ i o, ids = [i] ∧ findBf g i = some o ∧ o.p.ctrl = pl ∧ q o = true := by
  unfold oneWith at h; split at h
  · rename_i i
    cases hf : findBf g i with
    | none => rw [hf] at h; cases h
    | some o => rw [hf] at h; simp at h; exact ⟨i, o, rfl, hf, h⟩
  · cases h

/-- helper (definitional, no rule credit): devour counters add up over the creatures devoured -/
theorem devour_add (n a b : Nat) : devourCounters n (a + b) = devourCounters n a + devourCounters n b := by
  simp [devourCounters, Nat.mul_add]

/-- helper (definitional, no rule credit): devour [quality] sacrifices distinct creatures the caster controls -/
theorem devour_ok (q : GO → Bool) (g : Game) (pl : Nat) (ids : List Nat) (h : devourOK q g pl ids = true) :
    ids.Nodup ∧ ∀ i ∈ ids, ∃ o, findBf g i = some o ∧ o.p.ctrl = pl ∧ o.p.isCreature = true := by
  simp only [devourOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := h.2 i hi
  cases hf : findBf g i with
  | none => rw [hf] at this; cases this
  | some o => rw [hf] at this; simp at this; exact ⟨o, rfl, this.1.1, this.1.2⟩

/-- helper (definitional, no rule credit): improvise: tapped artifacts plus mana paid make exactly the generic total -/
theorem improvise_split (t k : Nat) : (improvisePay t k).2 + min t k = t := by
  simp [improvisePay]; omega

/-- helper (definitional, no rule credit): suspended exactly when in exile, with suspend, with a time counter -/
theorem suspended_iff (e s : Bool) (t : Nat) : suspended e s t = true ↔ e = true ∧ s = true ∧ 0 < t := by
  simp [suspended, and_assoc]

/-- helper (definitional, no rule credit): if either is no longer a creature, neither becomes paired: the table is unchanged -/
theorem pair_needs_both (ps : List (Nat × Nat)) (a b : Nat) (ca cb : Bool) (h : (ca && cb) = false) :
    pairIf ps a b ca cb = ps := by
  simp [pairIf, h]

/-- helper (definitional, no rule credit): after pairing a with b, every pair mentioning a or b is (a, b) -/
theorem pair_only_one (ps : List (Nat × Nat)) (a b : Nat) (p : Nat × Nat) (hp : p ∈ pair ps a b)
    (h : p.1 = a ∨ p.2 = a ∨ p.1 = b ∨ p.2 = b) : p = (a, b) := by
  simp only [pair, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  rcases hp with hp | ⟨_, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact hp
  · rcases h with h | h | h | h <;> contradiction

/-- helper (definitional, no rule credit): an Aura is bestowed afterwards exactly when it was bestowed and stays attached -/
theorem bestowed_iff (b a : Bool) : bestowedAfter b a = true ↔ b = true ∧ a = true := by
  simp [bestowedAfter]

/-- helper (definitional, no rule credit): a spell keeps mutating exactly when it was mutating and its target is legal -/
theorem mutating_iff (m t : Bool) : mutating m t = true ↔ m = true ∧ t = true := by
  simp [mutating]

/-- helper (definitional, no rule credit): a crew payment is legal exactly when no tapped creature "can't crew" -/
theorem crew_ok_iff (cant : Nat → Bool) (cs : List Nat) : KwStatus.crewOK cant cs = true ↔ ∀ i ∈ cs, cant i = false := by
  simp [KwStatus.crewOK]

/-- helper (definitional, no rule credit): conspire taps two different untapped creatures the caster controls -/
theorem conspire_distinct (u : Nat → Bool) (col : Nat → Nat) (sc : Nat) (cs : List Nat)
    (h : conspireOK u col sc cs = true) : ∃ a b, cs = [a, b] ∧ a ≠ b ∧ u a = true ∧ u b = true := by
  unfold conspireOK at h; split at h
  · rename_i a b
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨a, b, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩
  · cases h

/-- helper (definitional, no rule credit): demonstrate makes two copies (yours and the opponent's) exactly when you copy -/
theorem demonstrate_iff (c : Bool) : demonstrateCopies c = 2 ↔ c = true := by
  cases c <;> simp [demonstrateCopies]


/-- helper (definitional, no rule credit): a player has no speed until something sets it: the start condition holds exactly then -/
theorem no_speed_iff (s : SpeedNull.Speed) : SpeedNull.needsStart s = true ↔ s = none := by
  cases s <;> simp [SpeedNull.needsStart]

/-- helper (definitional, no rule credit): an effect reads speed 0 exactly for no speed or speed 0 -/
theorem speed_read_zero (s : SpeedNull.Speed) : SpeedNull.read s = 0 ↔ s = none ∨ s = some 0 := by
  cases s <;> simp [SpeedNull.read]

end CR.KwR98a

import CR.ExtStore
/-!
# Multiple instances, the remaining shapes (R33 breadth; CR/KwInstances has "redundant" and
# "each triggers separately")

702.5c enchant, 702.44d sunburst, 702.54c bloodthirst, 702.64c absorb, 702.67c fortify,
702.78b conspire, 702.152b blitz, 702.153b casualty, 702.157b squad, 702.175b offspring.

* PAID SEPARATELY (702.78b, 702.153b, 702.157b, 702.175b): instance k of an optional cost of spell
  sp has its own payment record (Game.ext tag 8, rows [spell id, instance, times paid]); the trigger
  of instance k reads only its own rows: a payment for another instance or spell changes nothing for k.
* ONE ALTERNATIVE COST (702.152b blitz): the spell records one alternative-cost index (Game.altp, 601.2b).
* EACH APPLIES SEPARATELY (702.44d, 702.54c, 702.64c): the instances' results add up; n equal
  instances give n times one.
* ALL / ANY: 702.5c enchant (every restriction holds), 702.67c fortify (any instance may be used).
-/
namespace CR.KwInstancesPaid
open CR CR.Gm CR.GameValid CR.Ext

def payTag : Nat := 8

def rowsFor (g : Game) (sp k : Nat) : List (List Int) :=
  (get g payTag).filter (fun r => r.head? == some (sp : Int) && r.getD 1 (-1) == (k : Int))

/-- how many times instance k of spell sp's optional cost was paid -/
def paid (g : Game) (sp k : Nat) : Nat := ((rowsFor g sp k).map (fun r => (r.getD 2 0).toNat)).sum

/-- record n payments for instance k of spell sp (bookkeeping only) -/
def pay (g : Game) (sp k n : Nat) : Game := put g payTag [(sp : Int), (k : Int), (n : Int)]

/-- THEOREM (paid separately): a payment for instance k adds exactly n to k -/
theorem pay_self (g : Game) (sp k n : Nat) : paid (pay g sp k n) sp k = paid g sp k + n := by
  simp [paid, rowsFor, pay, get_put, List.filter_append]

/-- THEOREM (each instance triggers on its own payment only): paying another instance changes nothing for k -/
theorem pay_other (g : Game) (sp k k' n : Nat) (h : k' ≠ k) : paid (pay g sp k' n) sp k = paid g sp k := by
  have e : (k' : Int) ≠ (k : Int) := by omega
  simp [paid, rowsFor, pay, get_put, List.filter_append, List.filter_cons, e]

/-- THEOREM: nor does a payment for another spell -/
theorem pay_other_spell (g : Game) (sp sp' k k' n : Nat) (h : sp' ≠ sp) : paid (pay g sp' k' n) sp k = paid g sp k := by
  have e : (sp' : Int) ≠ (sp : Int) := by omega
  simp [paid, rowsFor, pay, get_put, List.filter_append, List.filter_cons, e]

/-- payments as a generic effect: every loop invariant holds for them (EffI.gen) -/
def payE (sp k n : Nat) : EffI := .gen (fun _ o => o) (fun g => pay g sp k n) (fun _ => kept_id) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-! ## each applies separately -/

def sepTotal (fs : List (Game → Nat)) (g : Game) : Nat := (fs.map (· g)).sum

/-- THEOREM (702.44d/54c/64c): one more instance adds its own amount -/
theorem sep_cons (f : Game → Nat) (fs : List (Game → Nat)) (g : Game) : sepTotal (f :: fs) g = f g + sepTotal fs g := by
  simp [sepTotal]

/-- THEOREM: n equal instances give n times one instance -/
theorem sep_replicate (f : Game → Nat) (n : Nat) (g : Game) : sepTotal (List.replicate n f) g = n * f g := by
  induction n with
  | zero => simp [sepTotal]
  | succ n ih => rw [List.replicate_succ, sep_cons, ih, Nat.succ_mul]; omega

/-! ## all / any -/

/-- 702.5c: an Aura with several enchant instances may enchant only what all of them allow -/
def enchOK {α : Type} (rs : List (α → Bool)) (x : α) : Bool := rs.all (· x)

/-- 702.67c: a Fortification may use any of its fortify abilities -/
def fortOK {α : Type} (rs : List (α → Bool)) (x : α) : Bool := rs.any (· x)

/-- THEOREM (702.5c): another enchant instance can only restrict -/
theorem ench_cons {α : Type} (r : α → Bool) (rs : List (α → Bool)) (x : α) (h : enchOK (r :: rs) x = true) :
    enchOK rs x = true ∧ r x = true := by
  simp only [enchOK, List.all_cons, Bool.and_eq_true] at h; exact ⟨h.2, h.1⟩

/-- THEOREM (702.5c): an object matching every instance is legal -/
theorem ench_all {α : Type} (rs : List (α → Bool)) (x : α) (h : ∀ r ∈ rs, r x = true) : enchOK rs x = true := by
  simpa [enchOK] using h

/-- THEOREM (702.67c): another fortify instance can only add choices -/
theorem fort_cons {α : Type} (r : α → Bool) (rs : List (α → Bool)) (x : α) (h : fortOK rs x = true) :
    fortOK (r :: rs) x = true := by
  simp only [fortOK, List.any_cons, Bool.or_eq_true] at h ⊢; exact .inr h

/-- THEOREM (702.152b): with one alternative-cost record per spell, only one blitz instance is used -/
theorem one_alt (l : List (Nat × Nat)) (sp a b : Nat) (ha : (sp, a) ∈ l) (hb : (sp, b) ∈ l)
    (hu : (l.map (·.1)).Nodup) : a = b := by
  induction l with
  | nil => cases ha
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hu
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [← ha] at hb; cases hb; rfl
    · exact absurd ⟨_, hb, by rw [← ha]⟩ hu.1
    · exact absurd ⟨_, ha, by rw [← hb]⟩ hu.1
    · exact ih ha hb hu.2

end CR.KwInstancesPaid

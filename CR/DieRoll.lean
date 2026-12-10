/-!
# 706 Rolling a die

* 706.1a an N-sided die has outcomes 1..N (`natOK`); the outcome is an input of the game.
* 706.2  natural result = the face, before modifiers; result = natural result + all modifiers
         applied. The result is NOT clamped to 1..N (HOLES-FILLED 61, rulings: "numbers lower
         than 1, numbers higher than 6", "if the result is somehow negative").
* 706.2b several modifying effects: rerolls are considered first, then increases/decreases, so an
         increase is applied to the rerolled die, never lost with the old one.
* 706.3a results table: rows "N", "N1–N2", "N+"; the result picks the row, if any.
* 706.3c "Roll again": same kind of die, same modifiers.
* 706.5  doubles: the two results are equal (results, after modifiers: ruling Celebr-8000).
* 706.6  an ignored roll never happened; ignoring the lowest of several: the roller picks among ties.
* 706.7  the planar die counts as rolling a die but has no numerical result.
-/
namespace CR.Die

/-- 706.1a: r is a face of an N-sided die -/
def natOK (sides r : Nat) : Prop := 1 ≤ r ∧ r ≤ sides

structure Roll where
  sides : Nat
  nat : Nat                 -- 706.2 natural result
  mods : List Int := []     -- 706.2 the modifiers applied (an optional modifier not used is absent, 706.2a)
  planar : Bool := false    -- 706.7 the planar die

def total : List Int → Int
  | [] => 0
  | m :: ms => m + total ms

/-- 706.2: the result of the roll -/
def result (r : Roll) : Int := r.nat + total r.mods

/-! ## 706.2 -/

theorem no_mods (r : Roll) (h : r.mods = []) : result r = r.nat := by
  simp [result, h, total]

theorem total_append (a b : List Int) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih]; omega

theorem total_perm {a b : List Int} (h : a.Perm b) : total a = total b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [total, ih]
  | swap x y l => simp only [total]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- the order in which the modifiers are applied never matters -/
theorem mods_any_order (r : Roll) (ms : List Int) (h : r.mods.Perm ms) :
    result { r with mods := ms } = result r := by
  simp only [result, total_perm h]

/-- one more modifier shifts the result by exactly that amount -/
theorem one_more_mod (r : Roll) (m : Int) : result { r with mods := m :: r.mods } = result r + m := by
  simp only [result, total]; omega

/-- modifiers never change the natural result (what "natural result" looks at, ruling AFR) -/
theorem natural_kept (r : Roll) (ms : List Int) : ({ r with mods := ms } : Roll).nat = r.nat := rfl

/-- no clamp: with a face in 1..N the result can still leave that range, in either direction -/
theorem not_clamped_high (sides : Nat) (m : Int) (hm : 0 < m) :
    (sides : Int) < result { sides := sides, nat := sides, mods := [m] } := by
  simp only [result, total]; omega

theorem not_clamped_low (sides : Nat) (m : Int) (hm : m < 0) :
    result { sides := sides, nat := 1, mods := [m] } < 1 := by
  simp only [result, total]; omega

/-! ## 706.2b rerolls first, then increases/decreases -/

/-- the roll after a reroll modifier: a new face, the same die, the same increases and decreases -/
def reroll (r : Roll) (face : Nat) : Roll := { r with nat := face }

/-- the increases/decreases apply to the rerolled face -/
theorem reroll_then_add (r : Roll) (face : Nat) : result (reroll r face) = face + total r.mods := rfl

/-- applying an increase and then rerolling is the same as rerolling and then increasing: the
706.2b order (reroll first) is the only one, the increase is never lost -/
theorem add_survives_reroll (r : Roll) (face : Nat) (m : Int) :
    result (reroll { r with mods := m :: r.mods } face) = result (reroll r face) + m := by
  simp only [result, reroll, total]; omega

theorem reroll_same_die (r : Roll) (face : Nat) : (reroll r face).sides = r.sides := rfl

/-! ## 706.3a results table -/

/-- one row: results lo..hi (hi = none: "lo+"), and which effect it names -/
structure Row where
  lo : Int
  hi : Option Int
  eff : Nat

def Row.has (w : Row) (x : Int) : Bool :=
  decide (w.lo ≤ x) && (match w.hi with | none => true | some h => decide (x ≤ h))

/-- the effect for result x, if any -/
def lookup (t : List Row) (x : Int) : Option Nat := (t.find? (·.has x)).map (·.eff)

/-- the effect that happens belongs to a row whose range holds the result -/
theorem lookup_row (t : List Row) (x : Int) (e : Nat) (h : lookup t x = some e) :
    ∃ w, w ∈ t ∧ w.has x = true ∧ w.eff = e := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, List.mem_of_find?_eq_some hw, by simpa using List.find?_some hw, he⟩

/-- "if any": a result in no row's range causes no table effect (e.g. a modified result past the table) -/
theorem lookup_none (t : List Row) (x : Int) (h : ∀ w, w ∈ t → w.has x = false) : lookup t x = none := by
  simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none]
  intro w hw; simp [h w hw]

/-- some row holds the result: some effect happens -/
theorem lookup_some (t : List Row) (x : Int) (w : Row) (hw : w ∈ t) (hx : w.has x = true) :
    (lookup t x).isSome = true := by
  simp only [lookup, Option.isSome_map, List.find?_isSome]
  exact ⟨w, hw, hx⟩

/-- rows that do not overlap: the row holding the result is THE row used, wherever it stands -/
theorem lookup_disjoint (t : List Row) (x : Int) (w : Row) (hw : w ∈ t) (hx : w.has x = true)
    (hd : ∀ a, a ∈ t → ∀ b, b ∈ t → a.has x = true → b.has x = true → a = b) :
    lookup t x = some w.eff := by
  have hs := lookup_some t x w hw hx
  cases h : lookup t x with
  | none => simp [h] at hs
  | some e =>
    obtain ⟨v, hv, hvx, he⟩ := lookup_row t x e h
    rw [← he, hd v hv w hw hvx hx]

/-- a single-number row "N" -/
theorem single_row (n : Int) (e : Nat) (x : Int) : (Row.mk n (some n) e).has x = true ↔ x = n := by
  simp only [Row.has, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- an open row "N+" takes every result from N up, however large -/
theorem open_row (n : Int) (e : Nat) (x : Int) : (Row.mk n none e).has x = true ↔ n ≤ x := by
  simp [Row.has]

/-! ## 706.3c roll again -/

/-- the additional roll: the same kind of die, the same modifiers -/
def again (r : Roll) (face : Nat) : Roll := { r with nat := face }

theorem again_same (r : Roll) (face : Nat) :
    (again r face).sides = r.sides ∧ (again r face).mods = r.mods := ⟨rfl, rfl⟩

/-! ## 706.5 doubles -/

def doubles (a b : Roll) : Bool := result a == result b

theorem doubles_symm (a b : Roll) : doubles a b = doubles b a :=
by unfold doubles; exact BEq.comm

/-- doubles compare results, so equal faces with different modifiers are not doubles -/
theorem doubles_results (s f : Nat) (m : Int) (hm : m ≠ 0) :
    doubles { sides := s, nat := f } { sides := s, nat := f, mods := [m] } = false := by
  simp only [doubles, result, total, beq_eq_false_iff_ne, ne_eq]; omega

/-! ## 706.6 ignoring a roll -/

/-- the rolls that happened once roll i is ignored -/
def ignore (l : List Int) (i : Nat) : List Int := l.eraseIdx i

/-- an ignored roll never happened: one roll fewer is seen by everything that counts rolls
(triggers, effects), none if the index names no roll -/
theorem ignore_length (l : List Int) (i : Nat) (h : i < l.length) :
    (ignore l i).length = l.length - 1 := by
  simp [ignore, List.length_eraseIdx, h]

theorem ignore_sum (l : List Int) (i : Nat) (h : i < l.length) :
    total (ignore l i) + l[i] = total l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp only [ignore, List.eraseIdx_cons_zero, List.getElem_cons_zero, total]; omega
    | succ j =>
      have hj : j < xs.length := by simpa using h
      have := ih j hj
      simp only [ignore, List.eraseIdx_cons_succ, List.getElem_cons_succ, total] at *
      omega

/-- every roll that was not ignored is still there, unchanged -/
theorem ignore_sublist (l : List Int) (i : Nat) : (ignore l i).Sublist l := List.eraseIdx_sublist l i

/-- ties for the lowest: whichever of the tied rolls the player ignores, the rolls that remain
have the same total (the choice changes which die, not what was rolled) -/
theorem tie_same_total (l : List Int) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (h : l[i] = l[j]) : total (ignore l i) = total (ignore l j) := by
  have h1 := ignore_sum l i hi
  have h2 := ignore_sum l j hj
  omega

/-- ignoring a lowest roll leaves the largest possible total among all single ignores -/
theorem ignore_lowest_best (l : List Int) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (hlow : l[i] ≤ l[j]) : total (ignore l j) ≤ total (ignore l i) := by
  have h1 := ignore_sum l i hi
  have h2 := ignore_sum l j hj
  omega

/-! ## 706.7 the planar die -/

/-- did a player roll a die (what "whenever a player rolls one or more dice" looks at) -/
def rolled (_ : Roll) : Bool := true

/-- the numerical result, for effects that read, exchange or compare one -/
def numeric (r : Roll) : Option Int := if r.planar then none else some (result r)

theorem planar_is_a_roll (r : Roll) : rolled r = true := rfl

theorem planar_no_number (r : Roll) (h : r.planar = true) : numeric r = none := by
  simp [numeric, h]

theorem numbered_die (r : Roll) (h : r.planar = false) : numeric r = some (result r) := by
  simp [numeric, h]

end CR.Die

/-!
# 107.18 / 700.2i pawprint modes

700.2i: a spell lists modes, each with one or more pawprint symbols {P}, and "choose up to N {P}
worth of modes": its controller may choose any modes whose pawprints total at most N. 107.18: {P}
is not a cost, mana, counter or resource (nothing is paid or removed for it). 700.2d: a mode is
chosen at most once unless the spell allows repeats (`rep`).
`w i` = pawprints of mode i; a choice = list of mode indices.
-/
namespace CR.Pawprint

def worth (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: l => w i + worth w l

/-- 700.2i (+700.2d without `rep`) -/
def legal (w : Nat → Nat) (nModes n : Nat) (rep : Bool) (ch : List Nat) : Bool :=
  ch.all (· < nModes) && decide (worth w ch ≤ n) && (rep || decide ch.Nodup)

/-- "up to": choosing no mode is always allowed -/
theorem empty_ok (w nModes n rep) : legal w nModes n rep [] = true := by simp [legal, worth]

/-- worth is additive (each chosen mode counts its own pawprints, 700.2i) -/
theorem worth_append (w : Nat → Nat) (a b : List Nat) : worth w (a ++ b) = worth w a + worth w b := by
  induction a with
  | nil => simp [worth]
  | cons x xs ih => simp [worth, ih]; omega

/-- the order of the chosen modes doesn't matter -/
theorem worth_perm (w : Nat → Nat) (a b : List Nat) (h : a.Perm b) : worth w a = worth w b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [worth, ih]
  | swap x y l => simp [worth]; omega
  | trans _ _ i1 i2 => exact i1.trans i2

theorem worth_sub (w : Nat → Nat) (a b : List Nat) (h : a.Sublist b) : worth w a ≤ worth w b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => simp [worth]; omega
  | cons_cons x _ ih => simp [worth]; omega

theorem mem_le (w : Nat → Nat) (i : Nat) : ∀ (l : List Nat), i ∈ l → w i ≤ worth w l
  | [], h => by cases h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [worth]
    · have := mem_le w i xs h; simp [worth]; omega

/-- dropping modes from a legal choice keeps it legal -/
theorem sub_ok (w nModes n rep) (a b : List Nat) (hs : a.Sublist b) (h : legal w nModes n rep b = true) :
    legal w nModes n rep a = true := by
  simp only [legal, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun x hx => h1 x (hs.subset hx), Nat.le_trans (worth_sub w a b hs) h2⟩, ?_⟩
  rcases h3 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (by simpa using h3.sublist hs)

/-- a larger allowance never forbids a choice -/
theorem mono (w nModes n m rep) (ch : List Nat) (hnm : n ≤ m) (h : legal w nModes n rep ch = true) :
    legal w nModes m rep ch = true := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨⟨h.1.1, by omega⟩, h.2⟩

/-- a single mode worth more than N can never be chosen -/
theorem too_big (w nModes n rep) (i : Nat) (ch : List Nat) (hi : i ∈ ch) (hw : n < w i) :
    legal w nModes n rep ch = false := by
  have := mem_le w i ch hi
  have : decide (worth w ch ≤ n) = false := by simp; omega
  simp [legal, this]

theorem worth_one (l : List Nat) : worth (fun _ => 1) l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [worth, ih]; omega

/-- with every mode worth 1, "N {P} worth" is "up to N modes" -/
theorem unit_count (nModes n rep) (ch : List Nat) :
    legal (fun _ => 1) nModes n rep ch = (ch.all (· < nModes) && decide (ch.length ≤ n) && (rep || decide ch.Nodup)) := by
  simp [legal, worth_one]

end CR.Pawprint

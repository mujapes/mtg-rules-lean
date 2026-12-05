/-!
# 701.22 scry / 701.25 surveil / 701.29 fateseal / 701.17 mill as ONE library rule

Look at the top n cards (fewer if the library is smaller, 701.22b/701.17b), then split them into
three piles by a choice: back on top in a chosen order, bottom in a chosen order, graveyard.
* scry      = piles top + bottom           (701.22a)
* surveil   = piles top + graveyard        (701.25a)
* fateseal  = scry on an opponent's library (701.29a)
* mill      = all to graveyard, no choice  (701.17a)
The choice is input: `top`, `bot`, `gy` lists that must be a permutation of the looked-at cards.
-/
namespace CR.Lib

structure Split where
  top : List Nat
  bot : List Nat
  gy  : List Nat

/-- the choice uses exactly the looked-at cards, each once -/
def okSplit (seen : List Nat) (s : Split) : Prop := (s.top ++ s.bot ++ s.gy).Perm seen

/-- result: new library, cards put into the graveyard -/
def look (lib : List Nat) (n : Nat) (s : Split) : List Nat × List Nat :=
  (s.top ++ lib.drop n ++ s.bot, s.gy)

/-- no card is created or lost (library + graveyard part is a rearrangement) -/
theorem look_perm (lib : List Nat) (n : Nat) (s : Split) (h : okSplit (lib.take n) s) :
    ((look lib n s).1 ++ (look lib n s).2).Perm lib := by
  simp only [look, okSplit, List.perm_iff_count] at *
  intro a; have h1 := h a
  have e := congrArg (List.count a) (List.take_append_drop n lib)
  simp only [List.count_append] at *; omega

/-- 701.17a mill n: top n to graveyard -/
def mill (lib : List Nat) (n : Nat) := look lib n ⟨[], [], lib.take n⟩

theorem mill_count (lib : List Nat) (n : Nat) : (mill lib n).2.length = min n lib.length := by
  simp [mill, look]

/-- scry: nothing reaches the graveyard -/
def scryOK (seen : List Nat) (s : Split) : Prop := okSplit seen s ∧ s.gy = []
/-- surveil: nothing goes to the bottom -/
def survOK (seen : List Nat) (s : Split) : Prop := okSplit seen s ∧ s.bot = []

/-- scry/surveil keeping everything in order on top changes nothing -/
theorem keep_all (lib : List Nat) (n : Nat) : look lib n ⟨lib.take n, [], []⟩ = (lib, []) := by
  simp [look]

/-- scry 0 / surveil 0 do nothing (701.22b: looking at zero cards) -/
theorem look_zero (lib : List Nat) (s : Split) (h : okSplit (lib.take 0) s) : look lib 0 s = (lib, []) := by
  simp [okSplit] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp [look, h1, h2, h3]

/-- 701.24a shuffle: the new order is any permutation (randomness is input) -/
def shuffleOK (lib new : List Nat) : Prop := new.Perm lib

/-- 701.23a search: take out chosen cards meeting the quality, then shuffle (701.23 + 701.24).
`found` must be a sub-multiset of lib whose cards all have the quality; finding fewer
(even none) is allowed for a hidden quality (701.23b). -/
def searchOK (q : Nat → Bool) (lib found rest : List Nat) : Prop :=
  (found ++ rest).Perm lib ∧ ∀ c ∈ found, q c = true

theorem search_quality (q : Nat → Bool) (lib found rest : List Nat) (h : searchOK q lib found rest) :
    ∀ c ∈ found, q c = true := h.2

/-- finding nothing and shuffling leaves the same cards -/
theorem search_none (q : Nat → Bool) (lib new : List Nat) (h : shuffleOK lib new) : searchOK q lib [] new := by
  exact ⟨by simpa [shuffleOK] using h, by simp⟩

/-- searched-out cards + shuffled rest = the old library's cards -/
theorem search_shuffle_perm (q : Nat → Bool) (lib found rest new : List Nat) (h : searchOK q lib found rest)
    (hs : shuffleOK rest new) : (found ++ new).Perm lib :=
  (List.Perm.append_left found hs).trans h.1
end CR.Lib

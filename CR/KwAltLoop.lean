import CR.GameValidAllP5
/-!
# Alternative-cost keywords on the loop's castC: 702.148 cleave, 702.137 spectacle, 702.160 prototype (cost part) (R29)

The loop's cast input (`FIn.castC`) offers the card's alternative costs `Rules.alts nm` (118.9,
601.2b: at most one chosen, `costChoiceOK`), pays the chosen one as the base of the total cost
(`costA`, 601.2f), adds the chosen additional costs, and refuses an alternative cost on a cast
"without paying its mana cost" (118.9a, `freeChoiceOK`). A keyword that says "you may pay [cost]
rather than pay this spell's mana cost" is card data appending one entry to `alts` (`altR`).
* 702.148a cleave [cost] (first ability): alt_ok / alt_cost / alt_adds (the cleave cost, plus
  any additional costs chosen); 702.148b, the text change if it was paid, is GAPS 336 (the
  resolving effect `effMX` is not told which alternative cost was paid).
* 702.137a spectacle [cost]: the cost part is the same (`altR`); the condition "if an opponent lost
  life this turn" is GAPS 336 (`alts` is per card, not per game state). Spectacle's condition is
  stated here on the game's event log (`lostLifeThisTurn`) for the day `alts` reads the game.
* 702.160 prototype: the alternative characteristics are CR/Prototype + CR/ProtoCopy (719); its cost
  part is an alternative cost of the same shape (alt_cost).
* 118.9a: an alternative cost can't be combined with a free cast (alt_not_free).
-/
namespace CR.KwAltLoop
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- card data: card nm offers one more alternative cost c (cleave, spectacle, prototype, ...) -/
def altR (R : Rules) (nm : Nat) (c : Cost) : Rules :=
  { R with alts := fun n => if n = nm then R.alts n ++ [c] else R.alts n }

/-- THEOREM (601.2b): choosing the new alternative cost is a legal cost choice (no additional costs,
or any legal set of them) -/
theorem alt_ok (R : Rules) (nm : Nat) (c : Cost) (adds : List Nat)
    (ha : costChoiceOK R nm none adds = true) :
    costChoiceOK (altR R nm c) nm (some (R.alts nm).length) adds = true := by
  simp only [costChoiceOK, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
  refine ⟨⟨by simp [altR], ?_⟩, ha.2⟩
  have := ha.1.2
  exact this

/-- THEOREM (702.148a/702.137a, 601.2f): with no additional costs, the total cost is exactly the
alternative cost -/
theorem alt_cost (R : Rules) (nm : Nat) (c : Cost) :
    costA (altR R nm c) nm (some (R.alts nm).length) [] nm = c := by
  simp [costA, altR]

/-- 601.2f: additional costs are added on top of the alternative cost -/
theorem alt_adds (R : Rules) (nm : Nat) (c : Cost) (adds : List Nat) :
    costA (altR R nm c) nm (some (R.alts nm).length) adds nm =
      adds.foldl (fun c' j => costPlus c' ((R.adds nm).getD j { colored := {}, generic := 0 })) c := by
  simp [costA, altR]

/-- the old alternatives are still offered unchanged -/
theorem alt_keeps (R : Rules) (nm j : Nat) (c : Cost) (h : j < (R.alts nm).length) :
    (altR R nm c).alts nm = R.alts nm ++ [c] ∧ ((altR R nm c).alts nm)[j]? = (R.alts nm)[j]? := by
  simp [altR, List.getElem?_append_left h]

/-- other cards are untouched -/
theorem alt_other (R : Rules) (nm n : Nat) (c : Cost) (h : n ≠ nm) : (altR R nm c).alts n = R.alts n := by
  simp [altR, h]

/-- not choosing it: the normal mana cost (601.2f base) -/
theorem alt_none (R : Rules) (nm : Nat) (c : Cost) : costA (altR R nm c) nm none [] nm = R.cost nm := by
  simp [costA, altR]

/-- THEOREM (118.9a): a cast "without paying its mana cost" can't also use the alternative cost -/
theorem alt_not_free (x j : Nat) : freeChoiceOK true x (some j) = false := by
  simp [freeChoiceOK]

/-- 702.137a: "an opponent of pl lost life this turn", read from the game's event log since the
turn's start index st (119.3: a life change d < 0 is a loss) -/
def lostLifeThisTurn (evs : List Event) (st pl : Nat) : Bool :=
  (evs.drop st).any fun e => match e with
    | .lifeChg p d => p != pl && decide (d < 0)
    | _ => false

theorem lost_iff (evs : List Event) (st pl : Nat) :
    lostLifeThisTurn evs st pl = true ↔ ∃ p d, Event.lifeChg p d ∈ evs.drop st ∧ p ≠ pl ∧ d < 0 := by
  unfold lostLifeThisTurn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    cases e <;> simp at h
    exact ⟨_, _, he, h.1, h.2⟩
  · rintro ⟨p, d, he, hp, hd⟩
    exact ⟨_, he, by simp [hp, hd]⟩

/-- gains do not count -/
theorem gain_not_loss (pl p : Nat) (d : Int) (hd : 0 ≤ d) :
    lostLifeThisTurn [Event.lifeChg p d] 0 pl = false := by
  simp [lostLifeThisTurn]; omega

end CR.KwAltLoop

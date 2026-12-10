import CR.CommandDecks
/-!
# 701.33 abandon a scheme (R23, on the command-deck model of CR/CommandDecks, GAPS 312 standalone)

* 701.33a only a face-up ONGOING scheme can be abandoned (anything else: nothing happens)
* 701.33b abandoning turns it face down and puts it on the bottom of its owner's scheme deck
A scheme deck holds at most one copy of each scheme (904.3), so the card names the face-up entry.
-/
namespace CR.AbandonScheme
open CR CR.CmdDeck

def abandon (s : St) (c : Nat) : St :=
  if (c, true) ∈ s.up then
    { s with deck := s.deck ++ [c],
             up := s.up.filter (· != (c, true)),
             ids := ((s.up.zip s.ids).filter (fun x => x.1 != (c, true))).map (·.2) }
  else s

/-- 701.33a: a scheme that is not face up and ongoing can't be abandoned -/
theorem abandon_needs_ongoing (s : St) (c : Nat) (h : (c, true) ∉ s.up) : abandon s c = s := by
  simp [abandon, h]

/-- 701.33b: it goes to the bottom of the scheme deck -/
theorem abandon_bottom (s : St) (c : Nat) (h : (c, true) ∈ s.up) : (abandon s c).deck = s.deck ++ [c] := by
  simp [abandon, h]

/-- 701.33b: it is no longer face up -/
theorem abandon_down (s : St) (c : Nat) : (c, true) ∉ (abandon s c).up := by
  unfold abandon; split
  · simp
  · assumption

/-- the other face-up schemes stay face up -/
theorem abandon_others (s : St) (c : Nat) (x : Nat × Bool) (hx : x ∈ s.up) (hne : x ≠ (c, true)) :
    x ∈ (abandon s c).up := by
  unfold abandon; split
  · simp [hx, hne]
  · exact hx

/-- the rest of the deck keeps its order (the card goes under it) -/
theorem abandon_prefix (s : St) (c : Nat) : s.deck <+: (abandon s c).deck := by
  unfold abandon; split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

end CR.AbandonScheme

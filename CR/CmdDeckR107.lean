import CR.CommandDecks
/-!
# R107: planeswalking (901.11b/c) and setting a scheme in motion (904.9) on the command-deck state
(STANDALONE like CR/CommandDecks: the Game has no planar or scheme deck, GAPS 312)
-/
namespace CR.CmdDeck

/-- THEOREM (901.11b): the plane planeswalked to is the top card of the planar deck, face up as a
new object -/
theorem walk_to_top (s : St) (t : Nat) (r : List Nat) (hd : s.deck = t :: r) :
    (planeswalk s).up = [(t, false)] ∧ (planeswalk s).ids = [s.fresh] := by
  simp [planeswalk, hd]

/-- THEOREM (901.11c): planeswalking with several face-up cards walks away from ALL of them: each
goes to the bottom of the planar deck and none stays face up -/
theorem walk_away_all (s : St) (t : Nat) (r : List Nat) (hd : s.deck = t :: r) (c : Nat × Bool) (hc : c ∈ s.up) :
    c.1 ∈ (planeswalk s).deck ∧ (planeswalk s).up.length = 1 := by
  simp only [planeswalk, hd, List.cons_append]
  exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩

/-- 904.9: set the top scheme in motion (`ong` = card data: is it an ongoing scheme) -/
def setMotion (ong : Nat → Bool) (s : St) : St :=
  match s.deck with
  | [] => s
  | t :: r => { deck := r, up := s.up ++ [(t, ong t)], fresh := s.fresh + 1, ids := s.ids ++ [s.fresh] }

/-- THEOREM (904.9): the top card of the scheme deck leaves the deck and is face up, as a new object,
beside the schemes already face up -/
theorem motion_top (ong : Nat → Bool) (s : St) (t : Nat) (r : List Nat) (hd : s.deck = t :: r) :
    (setMotion ong s).deck = r ∧ (setMotion ong s).up = s.up ++ [(t, ong t)] ∧
    (setMotion ong s).ids = s.ids ++ [s.fresh] := by
  simp [setMotion, hd]

/-- THEOREM (904.9 + 904.10): a non-ongoing scheme just set in motion goes to the bottom of the
scheme deck at the next scheme SBA with nothing pending -/
theorem motion_then_bottom (ong : Nat → Bool) (s : St) (t : Nat) (r : List Nat) (hd : s.deck = t :: r)
    (ho : ong t = false) : t ∈ (schemeSba false (setMotion ong s)).deck := by
  rw [scheme_bottom]
  simp [setMotion, hd, ho]

end CR.CmdDeck

/-!
# 312.7 phenomenon and 314.6 scheme state-based actions, 311.6/312.6 new objects (R20, STANDALONE)

STANDALONE (GAPS 312): the Game has no planar deck, scheme deck or face-up plane/scheme slot.
A command deck: `deck` (top first) and the face-up cards `up` (card, ongoing?), each with a fresh
object id (311.6/312.6: turning face down / up makes a new object).
* 314.6 / 704.6e  scheme SBA: if no scheme trigger is pending or waiting, every face-up
  non-ongoing scheme is turned face down and put on the bottom of its owner's scheme deck
  (ongoing schemes stay, 205.4h)
* 312.7 / 704.6f  phenomenon SBA: a face-up phenomenon that is not the source of a pending
  trigger makes the planar controller planeswalk (701.31b: every face-up card to the bottom, then
  the top card face up)
-/
namespace CR.CmdDeck

structure St where
  deck : List Nat
  up : List (Nat × Bool)   -- face-up card, ongoing?
  fresh : Nat              -- next object id
  ids : List Nat           -- object id of each face-up card (same order as up)

/-- 314.6 -/
def schemeSba (pending : Bool) (s : St) : St :=
  if pending then s else
  { s with deck := s.deck ++ (s.up.filter (fun c => !c.2)).map (·.1),
           up := s.up.filter (·.2),
           ids := ((s.up.zip s.ids).filter (fun c => c.1.2)).map (·.2) }

def schemeApplies (pending : Bool) (s : St) : Bool := !pending && s.up.any (fun c => !c.2)

theorem scheme_waits (s : St) : schemeSba true s = s := by simp [schemeSba]

/-- ongoing schemes stay face up; nothing else does -/
theorem scheme_up (s : St) : (schemeSba false s).up = s.up.filter (·.2) := by simp [schemeSba]

theorem scheme_ongoing_stays (s : St) (c : Nat × Bool) (h : c ∈ s.up) (ho : c.2 = true) :
    c ∈ (schemeSba false s).up := by
  simp [schemeSba, h, ho]

/-- the non-ongoing ones go to the bottom of the deck, in order -/
theorem scheme_bottom (s : St) : (schemeSba false s).deck = s.deck ++ (s.up.filter (fun c => !c.2)).map (·.1) := by
  simp [schemeSba]

/-- 704.3: after the SBA it no longer applies -/
theorem scheme_stable (p : Bool) (s : St) : schemeApplies p (schemeSba p s) = false := by
  cases p
  · simp [schemeApplies, schemeSba, List.any_filter]
  · simp [schemeApplies]

/-- cards are neither lost nor made -/
theorem scheme_count (p : Bool) (s : St) :
    (schemeSba p s).deck.length + (schemeSba p s).up.length = s.deck.length + s.up.length := by
  cases p
  · simp only [schemeSba, Bool.false_eq_true, ite_false, List.length_append, List.length_map]
    have key : ∀ l : List (Nat × Bool), (l.filter (fun c => !c.2)).length + (l.filter (·.2)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x t ih => cases hx : x.2 <;> simp [List.filter_cons, hx] <;> omega
    have := key s.up; omega
  · simp [schemeSba]

/-- 701.31b: planeswalk = every face-up plane/phenomenon goes to the bottom of the planar deck,
then the top card is turned face up as a new object (311.6/312.6) -/
def planeswalk (s : St) : St :=
  match s.deck ++ s.up.map (·.1) with
  | [] => { s with up := [], ids := [] }
  | t :: r => { deck := r, up := [(t, false)], fresh := s.fresh + 1, ids := [s.fresh] }

/-- 312.7: a face-up phenomenon `ph` that is not the source of a pending trigger -/
def phenSba (pending : Bool) (ph : Nat × Bool) (s : St) : St :=
  if !pending && s.up.contains ph then planeswalk s else s

theorem phen_waits (ph) (s : St) : phenSba true ph s = s := by simp [phenSba]

/-- 312.7 + 701.31b: the face-up cards go under, the top card of the planar deck comes up -/
theorem phen_walks (ph : Nat × Bool) (s : St) (t : Nat) (r : List Nat) (hd : s.deck = t :: r) (hu : ph ∈ s.up) :
    (phenSba false ph s).deck = r ++ s.up.map (·.1) ∧ (phenSba false ph s).up = [(t, false)] := by
  simp [phenSba, hu, planeswalk, hd]

/-- 701.31b: no card is lost or made -/
theorem walk_count (s : St) (hn : s.deck ++ s.up.map (·.1) ≠ []) :
    (planeswalk s).deck.length + (planeswalk s).up.length = s.deck.length + s.up.length := by
  unfold planeswalk; split
  · contradiction
  · rename_i t r h
    have := congrArg List.length h; simp at this ⊢; omega

/-- 311.6/312.6: the card turned face up is a new object (a fresh id never used before) -/
theorem walk_new_object (s : St) (t : Nat) (r : List Nat) (hd : s.deck = t :: r)
    (hf : ∀ i ∈ s.ids, i < s.fresh) :
    (planeswalk s).ids = [s.fresh] ∧ s.fresh ∉ s.ids := by
  refine ⟨by simp [planeswalk, hd], fun h => ?_⟩
  have := hf _ h; omega

end CR.CmdDeck

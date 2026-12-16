import CR.CovW3_K26
/-!
# W3 K26: the monarch / initiative passing on when its holder leaves (726.4, 727.4, full) and ascend on
# instants and sorceries (702.131a)
-/
namespace CR.CovW3_K26c
open CR CR.Gm CR.GameValid CR.KwTrigRes CR.CovW3_K26


/-- 726.4/727.4: the holder: the recorded player while in the game; otherwise the active player if in
the game; otherwise the next player in turn order still in the game; otherwise nobody -/
def holderF (ext : Nat → List (List Int)) (pls : List SB.Pl) (apl tag : Nat) : Option Nat := holderV ext pls apl tag

/-- THEOREM (726.4, 727.4): when the holder has left the game, the designation goes to the active player
if they are still in the game, and otherwise to the next player in turn order who is; if no player is
still in the game, nobody holds it -/
theorem holder_leaves (ext : Nat → List (List Int)) (pls : List SB.Pl) (apl tag : Nat) (i : Int) (rest : List Int)
    (hl : (ext tag).getLast? = some (i :: rest)) (hout : inGame pls i.toNat = false) :
    holderF ext pls apl tag = (if inGame pls apl then some apl else CovW3_K26.nextIn pls apl) ∧
    (inGame pls apl = false → ∀ q, CovW3_K26.nextIn pls apl = some q → inGame pls q = true) ∧
    ((∀ q, inGame pls q = false) → holderF ext pls apl tag = none) := by
  refine ⟨by simp [holderF, holderV, UNowPT.titleHolder, hl, hout], fun _ q hq => ?_, fun hall => ?_⟩
  · unfold CovW3_K26.nextIn UNowPT.nextTitleSeat at hq; exact List.find?_some hq
  · have h1 : inGame pls apl = false := hall apl
    have h2 : CovW3_K26.nextIn pls apl = none := by
      unfold CovW3_K26.nextIn UNowPT.nextTitleSeat
      rw [List.find?_eq_none]
      intro x _
      change inGame pls x ≠ true
      rw [hall x]
      decide
    simp [holderF, holderV, UNowPT.titleHolder, hl, hout, h1, h2]

/-- the city's blessing: extension-store tag 68 rows [player] (a designation for the rest of the game) -/
def cityTag : Nat := 68
def blessed (g : Game) (pl : Nat) : Bool := (g.ext cityTag).any (fun r => r.head? == some (pl : Int))
def permsOf (g : Game) (pl : Nat) : Nat := (g.objs.filter (fun o => o.zone == .battlefield && o.p.ctrl == pl)).length

/-- 702.131a: ascend on an instant or sorcery spell, as it resolves -/
def ascendE (pl : Nat) : EffI :=
  ifE (fun g => decide (10 ≤ permsOf g pl) && !blessed g pl)
    (.book (fun g => Ext.put g cityTag [(pl : Int)]) (Ext.put_book cityTag (fun _ => [(pl : Int)])))

/-- THEOREM (702.131a): if pl controls ten or more permanents and doesn't have the city's blessing, pl
gets it (and keeps it: the record is never removed); otherwise nothing happens -/
theorem ascend_eff (pl : Nat) (g : Game) :
    (10 ≤ permsOf g pl → blessed g pl = false → blessed ((ascendE pl).run g) pl = true) ∧
    ((10 ≤ permsOf g pl ∧ blessed g pl = false) ∨ (ascendE pl).run g = g) := by
  refine ⟨fun h1 h2 => ?_, ?_⟩
  · have hc : (decide (10 ≤ permsOf g pl) && !blessed g pl) = true := by simp [h1, h2]
    rw [ascendE, ifE_run, if_pos hc]
    show blessed (Ext.put g cityTag [(pl : Int)]) pl = true
    simp [blessed, Ext.put]
  · by_cases h : (decide (10 ≤ permsOf g pl) && !blessed g pl) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h; exact .inl h
    · right; rw [ascendE, ifE_run, if_neg h]

end CR.CovW3_K26c

import CR.KwSolved
/-!
# 702.193 Power-up on the loop (R31, GAPS 340 (2))

R31 hub (GameActivate): an activated ability may carry `Ab.pup = some r` (r = the permanent's mana
cost, card data). The loop's activation (actBf) pays `actCost g src a`: while the source entered the
battlefield this turn (`enteredTurn`: a zone event onto the battlefield or a token creation naming it
among this turn's events, Game.tst), the cost is reduced by r following 702.193b/118.7 (`redBy`);
"Activate this ability only once" is the game-long per-object ledger of exhaust (Ab.once, Game.exh).
Theorems:
* actCost_plain: no power-up: the printed cost
* actCost_entered / actCost_later: entered this turn: reduced; otherwise: the printed cost
* redBy_generic: 702.193b generic reduces generic
* redBy_colour: a coloured symbol reduces the same symbol, its excess reduces generic
* redBy_snow: {S} is never reduced
-/
namespace CR.PowerUp
open CR CR.Gm

theorem actCost_plain (g : Game) (src : Nat) (a : Ab) (h : a.pup = none) : actCost g src a = a.mana := by
  simp [actCost, h]

theorem actCost_entered (g : Game) (src : Nat) (a : Ab) (r : Cost) (h : a.pup = some r)
    (he : enteredTurn g src = true) : actCost g src a = redBy a.mana r := by
  simp [actCost, h, he]

theorem actCost_later (g : Game) (src : Nat) (a : Ab) (r : Cost) (h : a.pup = some r)
    (he : enteredTurn g src = false) : actCost g src a = a.mana := by
  simp [actCost, h, he]

/-- THEOREM (702.193b): generic mana in the mana cost reduces generic mana in the cost -/
theorem redBy_generic (k : Cost) (n : Nat) :
    (redBy k { colored := {}, generic := n }).generic = k.generic - n ∧
    (redBy k { colored := {}, generic := n }).colored = k.colored := by
  cases k with
  | mk col gen sn => cases col; simp [redBy]

/-- THEOREM (702.193b): a coloured symbol reduces the same symbol; the excess reduces generic -/
theorem redBy_colour (k : Cost) (m : Nat) :
    (redBy k { colored := { r := m }, generic := 0 }).colored.r = k.colored.r - m ∧
    (redBy k { colored := { r := m }, generic := 0 }).generic = k.generic - (m - k.colored.r) := by
  cases k with
  | mk col gen sn => cases col; simp [redBy]

/-- {S} symbols are not reduced (107.4h: they are paid with snow mana) -/
theorem redBy_snow (k r : Cost) : (redBy k r).snowS = k.snowS := rfl

/-- 702.193a: entered this turn = an entering event among this turn's events -/
theorem entered_of_event (g : Game) (src old : Nat) (fr : Zone)
    (h : Event.zone old src fr .battlefield ∈ g.evs.drop g.tst) : enteredTurn g src = true := by
  unfold enteredTurn; exact List.any_eq_true.mpr ⟨_, h, by simp⟩

end CR.PowerUp

import CR.KwColour
/-!
# 107.13 / 204.2 / 202.2 colour indicators on the printed colour (SB.printedColor)

204.2: an object with a colour indicator is each colour it denotes; 202.2: plus the colours of its
mana symbols; 202.2b: no coloured symbols and no indicator = colourless. Colours are bits.
-/
namespace CR.ColorInd
open CR.SB

theorem fold_or (l : List Nat) (a : Nat) : l.foldl (· ||| ·) a = a ||| l.foldl (· ||| ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, ih (0 ||| x)]; simp [Nat.or_assoc]

/-- 204.2: every colour of the indicator is a colour of the object -/
theorem has_indicator (syms : List Nat) (c i : Nat) (hi : c.testBit i = true) :
    (printedColor syms (some c)).testBit i = true := by
  unfold printedColor; rw [fold_or]; simp [Nat.testBit_or, hi]

/-- 202.2 + 204.2: the printed colour is exactly indicator OR symbols -/
theorem split (syms : List Nat) (ind : Option Nat) :
    printedColor syms ind = ind.getD 0 ||| printedColor syms none := by
  unfold printedColor; rw [fold_or]; simp

/-- 202.2b: no coloured mana symbol and no indicator: colourless -/
theorem colourless (syms : List Nat) (h : ∀ c ∈ syms, c = 0) : printedColor syms none = 0 := by
  unfold printedColor
  induction syms with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Option.getD_none, h x (by simp), Nat.zero_or]
    exact ih (fun c hc => h c (by simp [hc]))

/-- 204.1 (usually on cards without a mana cost): with no symbols the colour IS the indicator -/
theorem no_cost (c : Nat) : printedColor [] (some c) = c := rfl

/-- Record the printed mana symbols and color indicator in the base
color bits used by the game's characteristic readers. -/
def setPrintedColor (card : Perm) (symbols : List Nat) (indicator : Option Nat) : Perm :=
  { card with color := printedColor symbols indicator }

/-- Without later color-changing effects, the normal color reader includes
every color denoted by the printed indicator. -/
theorem indicator_color_now (g : CR.Gm.Game) (card : Perm) (symbols : List Nat) (indicator kind : Nat)
    (hc : indicator.testBit kind = true) (hcopy : CR.Gm.l1Hit g card.id = false)
    (he : g.ceffs = []) (hl : CR.Gm.lsAll g 5 .color = []) :
    (CR.Gm.colNow g (setPrintedColor card symbols (some indicator))).testBit kind = true := by
  rw [CR.KwColour.colNow_base g _ he hl, CR.Gm.l1_plain g (setPrintedColor card symbols (some indicator)) hcopy]
  exact has_indicator symbols indicator kind hc

end CR.ColorInd

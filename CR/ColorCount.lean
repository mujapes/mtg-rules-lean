import CR.Game
import CR.ColorIndicator
import CR.Dig
/-!
# 105.2a-c, 202.2c: monocoloured, multicoloured, colourless on the loop's colour count (R36)

* 105.2a "A monocolored object is exactly one of the five colors."
* 105.2b "A multicolored object is two or more of the five colors."
* 105.2c "A colorless object has no color."
* 202.2c "An object with two or more different colored mana symbols in its mana cost is each of the
  colors of those mana symbols."
The loop counts colours with `Gm.nCol` (bits 0-4 = W U B R G, SB.Col) on the current colour `Gm.colNow`
(layer 5 over the printed colour SB.printedColor = mana symbols OR colour indicator, 202.2/204.2); every
protection/landwalk quality check reads that count (Qual case 7, 105.4). Theorems for all colour values.
-/
namespace CR.ColorCount
open CR CR.Gm CR.SB

/-- the five colour bits of c, as a sum -/
theorem nCol_eq (c : Nat) : nCol c = (if c.testBit 0 then 1 else 0) + (if c.testBit 1 then 1 else 0) +
    (if c.testBit 2 then 1 else 0) + (if c.testBit 3 then 1 else 0) + (if c.testBit 4 then 1 else 0) := by
  unfold nCol
  simp only [List.range_succ, List.range_zero, List.nil_append, List.countP_append, List.countP_cons,
    List.countP_nil]
  omega

/-- THEOREM (105.2c): colourless (count 0) = none of the five colour bits -/
theorem colourless_iff (c : Nat) : nCol c = 0 ↔ ∀ i < 5, c.testBit i = false := by
  rw [nCol_eq]
  constructor
  · intro h i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      (cases hb : c.testBit _ <;> simp_all <;> split at h <;> omega)
  · intro h
    simp [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

/-- THEOREM (105.2a/b): two different colours make an object multicoloured (count at least 2) -/
theorem two_colours (c i j : Nat) (hi5 : i < 5) (hj5 : j < 5) (hij : i ≠ j)
    (hi : c.testBit i = true) (hj : c.testBit j = true) : 2 ≤ nCol c := by
  have hfi : (if c.testBit i then 1 else 0) = 1 := by simp [hi]
  have hfj : (if c.testBit j then 1 else 0) = 1 := by simp [hj]
  rw [nCol_eq]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases ‹i = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;>
  rcases ‹j = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl <;> omega

/-- every bit of a symbol in the cost is a bit of the printed colour -/
theorem sym_bit (syms : List Nat) (ind : Option Nat) (x i : Nat) (hx : x ∈ syms) (hb : x.testBit i = true) :
    (printedColor syms ind).testBit i = true := by
  unfold printedColor
  induction syms generalizing ind with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · rw [ColorInd.fold_or]; simp [Nat.testBit_or, hb]
    · have := ih (some (ind.getD 0 ||| y)) h
      simpa using this

/-- THEOREM (202.2c): a mana cost with symbols of two different colours prints an object that is each of
them, hence multicoloured (105.2b) -/
theorem two_symbols_multicoloured (syms : List Nat) (ind : Option Nat) (x y i j : Nat)
    (hx : x ∈ syms) (hy : y ∈ syms) (hi5 : i < 5) (hj5 : j < 5) (hij : i ≠ j)
    (hxi : x.testBit i = true) (hyj : y.testBit j = true) :
    (printedColor syms ind).testBit i = true ∧ (printedColor syms ind).testBit j = true ∧
      2 ≤ nCol (printedColor syms ind) :=
  ⟨sym_bit _ _ x i hx hxi, sym_bit _ _ y j hy hyj,
    two_colours _ i j hi5 hj5 hij (sym_bit _ _ x i hx hxi) (sym_bit _ _ y j hy hyj)⟩

/-- THEOREM (202.2b + 105.2c): no coloured symbol and no indicator: colour count 0 -/
theorem no_symbols_colourless (syms : List Nat) (h : ∀ c ∈ syms, c = 0) : nCol (printedColor syms none) = 0 := by
  rw [ColorInd.colourless syms h]; rfl

/-- Each colored option of a hybrid or Phyrexian symbol contributes to
the base color read by the game, independently of how it was paid for. -/
theorem printed_option_color_now (g : Game) (card : Perm) (symbols : List Dig.PrintedManaSymbol)
    (indicator : Option Nat) (options : List MVSymbols.Opt) (color : Fin 5)
    (symbol : .fixed options ∈ symbols) (option : .colored color ∈ options)
    (hcopy : l1Hit g card.id = false) (he : g.ceffs = []) (hl : lsAll g 5 .color = []) :
    (colNow g (Dig.withPrintedManaColor card symbols indicator)).testBit color.val = true := by
  rw [KwColour.colNow_base g _ he hl, l1_plain g (Dig.withPrintedManaColor card symbols indicator) hcopy]
  apply sym_bit _ _ (Dig.printedManaColors (.fixed options))
  · exact List.mem_map.mpr ⟨_, symbol, rfl⟩
  · apply sym_bit _ _ (MVSymbols.colorOf (.colored color))
    · exact List.mem_map.mpr ⟨_, option, rfl⟩
    · simp [MVSymbols.colorOf]

/-- THEOREM (105.2 on the loop): with no colour-changing effect (613.1e layer 5), the current colour the loop
counts is the printed one as layer 1 leaves it (copy effects, face-down 613.2b: l1; = s.color by l1_plain when neither) -/
theorem colNow_printed (g : Game) (s : Perm) (h : g.ceffs = []) (hs : lsAll g 5 .color = []) : colNow g s = (l1 g s).color := by
  rw [colNow_old g s hs]; simp [colOld, h]

end CR.ColorCount

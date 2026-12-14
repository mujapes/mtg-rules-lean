import CR.GameValidAllP4
import CR.XCost
/-!
# 107.3 X in the game's casting (R17, GAPS 306: XCost connected)

The loop's cast input `FIn.castC i md x ...` carries the announced X (601.2b) and pays
`costX R nm x`: the card's cost with every one of its `R.xs nm` {X} symbols read as x generic.
This is exactly the standalone `XCost.at` with base `R.cost nm` and `R.xs nm` symbols, so every
XCost theorem (at_succ, payable_mono, mv_on_stack ...) holds for the real cast. 107.3b: the loop's
free cast check `freeChoiceOK` is XCost.legalX (a cast without paying its mana cost has X = 0).
-/
namespace CR.XCast
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- the X cost of card nm as the standalone machine sees it -/
def xcOf (R : Rules) (nm : Nat) : XCost.XCost := ⟨R.cost nm, R.xs nm⟩

/-- 107.3a/107.3i: the game's cast cost with X = x is XCost.at x -/
theorem costX_at (R : Rules) (nm x : Nat) : costX R nm x nm = (xcOf R nm).at x := by
  simp [costX, xcOf, XCost.XCost.at, Nat.mul_comm]

/-- announcing X changes only the cost of the card being cast -/
theorem costX_other (R : Rules) (nm x n : Nat) (h : n ≠ nm) : costX R nm x n = R.cost n := by
  simp [costX, h]

/-- X = 0 is the printed cost (107.3: X is a number like any other; 0 adds nothing) -/
theorem costX_zero (R : Rules) (nm : Nat) : costX R nm 0 = R.cost := by
  funext n; by_cases h : n = nm <;> simp [costX, h]

/-- 107.3b on the loop: a free cast accepted by freeChoiceOK has a legal X in the XCost sense -/
theorem free_legalX (fr : Bool) (x : Nat) (alt : Option Nat) (h : freeChoiceOK fr x alt = true) :
    XCost.legalX fr x = true := by
  cases fr <;> simp_all [freeChoiceOK, XCost.legalX]

/-- 107.3b: a free cast with X > 0 is refused by the loop -/
theorem free_pos_refused (x : Nat) (alt : Option Nat) (hx : 0 < x) : freeChoiceOK true x alt = false := by
  simp [freeChoiceOK]; omega

/-- each further point of X costs one more generic per {X} symbol (XCost.at_succ on the game) -/
theorem costX_succ (R : Rules) (nm x : Nat) :
    (costX R nm (x + 1) nm).generic = (costX R nm x nm).generic + R.xs nm := by
  rw [costX_at, costX_at]; exact XCost.at_succ _ _

/-- The cast cost and the resolving spell use the same announced X.
The cost counts that value once for each X symbol. -/
theorem cost_and_effect_X (R : Rules) (s : FC) (name spell mode x : Nat) (targets : List Tgt)
    (hc : s.chs.lookup spell = some (mode, x, targets)) (hd : s.dvs.lookup spell = none) :
    (costX R name x name).generic = (R.cost name).generic + R.xs name * x ∧
      effChosen R s.chs s.kicks (spell, 0) s.dvs =
        R.effMX (spell, 0) mode x ((s.kicks.lookup spell).getD []) := by
  constructor
  · rw [costX_at]
    rfl
  · simp [effChosen, hc, hd]

/-- A morph-like special action reads the acting player's X choice when
its cost is computed. Unconfigured actions have zero X symbols. -/
def withTurnUpX (R : Rules) (symbols : Game → Nat → Nat) (choiceKey : Nat → Nat) : Rules :=
  let chosen := fun g id => (findBf g id).map (fun o => g.picks (o.p.ctrl, choiceKey id))
  { R with
    upCost := fun g id =>
      let cost : XCost.XCost := ⟨R.upCost g id, symbols g id⟩
      cost.at ((chosen g id).getD 0)
    upChoice := fun g id =>
      if symbols g id = 0 then R.upChoice g id else chosen g id }

theorem turn_up_X_payment (R : Rules) (symbols : Game → Nat → Nat) (choiceKey : Nat → Nat)
    (c : CS) (pl id : Nat) (o : GO) (x : Nat)
    (hf : findBf c.ps.s.g id = some o) (hc : o.p.ctrl = pl)
    (hx : c.ps.s.g.picks (pl, choiceKey id) = x) :
    upPay (withTurnUpX R symbols choiceKey) c pl id =
      payS c pl (({ base := R.upCost c.ps.s.g id, xs := symbols c.ps.s.g id } : XCost.XCost).at x) := by
  simp [upPay, withTurnUpX, hf, hc, hx]

/-- The same choice used for the cost is available to other abilities of the
permanent after its successful turn-face-up special action. -/
theorem turn_up_X_record (R : Rules) (symbols : Game → Nat → Nat) (choiceKey : Nat → Nat)
    (g : Game) (id : Nat) (o : GO) (hf : findBf g id = some o) (hx : symbols g id ≠ 0) :
    turnUpX (upG g id ((withTurnUpX R symbols choiceKey).upChoice g id)) id =
      g.picks (o.p.ctrl, choiceKey id) := by
  simp [withTurnUpX, hf, hx, turnUpX_chosen]

end CR.XCast

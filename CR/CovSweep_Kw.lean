import CR.KwEscapeLoop
import CR.KwForetellDown
/-!
# Sweep: keyword records read by the machine (702.138c escape counters, 702.143c foretold)

* 702.138c: the machine's entry step for a resolving permanent spell (Game.entS, applied by
  GameValidStack.moveStackObj) takes the counters it enters with from the entry hook Game.entH, which
  reads the alternative cost paid for the spell (Game.altp, written by the cast). "Escapes with
  counters" is the hook `escH`: with the escape cost paid it enters with them, else it doesn't.
* 702.143c: foretelling is the exile special action of kind 3 (Rules.exSAk, GameValidAll.saK); the card
  it exiles (the new object g0.fresh) is the one marked foretold (Game.dpile key 143); no other exile
  special action marks a card foretold.
-/
namespace CR.CovSweep_Kw
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- "escapes with k counters of kind c" for escape alternative cost j, as entry-hook card data -/
def escH (j c k : Nat) : List (Nat × Nat) → List (Nat × Nat) → (Nat → List (List Int)) → GO → SB.Perm → SB.Perm :=
  fun altp _ _ o p => if altp.lookup o.p.id = some j then { p with ctrs := p.ctrs ++ List.replicate k c } else p

/-- THEOREM (702.138c): a permanent that "escapes with" counters enters with them exactly when the spell
it was escaped (its escape cost j was the alternative cost paid); otherwise its counters are unchanged -/
theorem escapes_with_counters (g : Game) (o : GO) (p : SB.Perm) (j c k : Nat) (hh : g.entH = escH j c k) :
    (g.altp.lookup o.p.id = some j → (entS g o .battlefield p).ctrs = p.ctrs ++ List.replicate k c) ∧
    (g.altp.lookup o.p.id ≠ some j → (entS g o .battlefield p).ctrs = p.ctrs) := by
  constructor <;> intro h <;> simp [entS, hh, escH, h]

/-- THEOREM (702.143c): foretelling a card is the foretell special action (kind 3): the card it exiles is
then foretold (pile key 143) and the owner may look at it; an exile special action of another kind marks
no card foretold -/
theorem foretold_by_action (owner : Nat) (g0 g1 : Game) (k : Nat) :
    (k = 3 → (g0.fresh, g0.cleanups, 143) ∈ (saK k owner g0 g1).dpile ∧ (owner, g0.fresh) ∈ (saK k owner g0 g1).dlook) ∧
    (k ≠ 3 → (saK k owner g0 g1).dpile = g1.dpile) := by
  constructor <;> intro h <;> simp [saK, h]

end CR.CovSweep_Kw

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

/-- THEOREM (702.138c, R9: the rule is the game's own entry code, card data = an ext 92 row [name, j, c, k]):
for every game, a permanent whose card "escapes with k counters of kind c" (escape cost j) enters with them
exactly when the alternative cost paid for the spell was j; otherwise the rule adds none -/
theorem escapes_with_counters (g : Game) (o : GO) (p : SB.Perm) (up : faceDownEntry g o = false) (j c k : Nat)
    (hr : (g.ext 92).find? (fun r => r.head? == some ((o.p.name : Nat) : Int)) = some [(o.p.name : Int), (j : Int), (c : Int), (k : Int)]) :
    (g.altp.lookup o.p.id = some j → List.replicate k c <:+: (entS g o .battlefield p).ctrs) ∧
    (g.altp.lookup o.p.id ≠ some j → EntR.escC g.altp g.ext o = []) := by
  constructor <;> intro h
  · rw [entS_ctrs _ _ _ up]; refine ⟨p.ctrs ++ List.replicate (EntR.impNV g.altp g.ext o.p.id o.p.name) 4 ++ List.replicate (EntR.nOf g.ext 71 o.p.name) 4 ++ List.replicate (EntR.nOf g.ext 72 o.p.name) 0 ++ List.replicate (EntR.nOf g.ext 73 o.p.id) 0 ++ (p.kwp.filter (fun v => v.1 == 205)).flatMap (fun v => List.replicate v.2 40), EntR.sunCharge g.ext o, ?_⟩
    simp only [EntR.addC, EntR.escC, hr, List.append_nil]
    simp [h]
  · simp [EntR.escC, hr, h]

/-- THEOREM (702.143c): foretelling a card is the foretell special action (kind 3): the card it exiles is
then foretold (pile key 143) and the owner may look at it; an exile special action of another kind marks
no card foretold -/
theorem foretold_by_action (owner : Nat) (g0 g1 : Game) (k : Nat) :
    (k = 3 → (g0.fresh, g0.cleanups, 143) ∈ (saK k owner g0 g1).dpile ∧ (owner, g0.fresh) ∈ (saK k owner g0 g1).dlook) ∧
    (k ≠ 3 → (saK k owner g0 g1).dpile = g1.dpile) := by
  constructor <;> intro h <;> simp [saK, h]

end CR.CovSweep_Kw

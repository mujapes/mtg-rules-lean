import CR.GameValidP3
import CR.CovW1_K13
/-!
# Sweep: counters of an object that left, read from last-known information (122.8, 122.9)

The machine's battlefield mover (GameMove.moveBf) appends the permanent's last record to Game.lki as it
leaves (W1 H3); the activation's "sacrifice this" cost (GameActivate.sacSelf) goes through moveBf.
An ability that "puts its counters on another object" after the first one left reads the counts from
that record: `lkiPut src tgt` puts on tgt as many plus-one and minus-one counters as src had when it left.
-/
namespace CR.CovSweep_Lki
open CR CR.Gm CR.GameValid

/-- the newest last-known record of object src (none: it never left the battlefield) -/
def lkiOf (g : Game) (src : Nat) : Option SB.Perm := g.lki.reverse.find? (·.id == src)

/-- put on tgt the same number of plus-one and minus-one counters src had as it last existed on the battlefield -/
def lkiPut (src tgt : Nat) : EffI :=
  .look (fun g => ((lkiOf g src).map (·.plus)).getD 0) fun a =>
  .look (fun g => ((lkiOf g src).map (·.minus)).getD 0) fun b => .prims src [.plus tgt a, .minus tgt b]

/-- the mover records the permanent that left as the newest last-known record of its id -/
theorem moveBf_lki (g : Game) (src : Nat) (z : Zone) (o : GO) (hf : findBf g src = some o) :
    lkiOf (moveBf g src z) src = some (lastKnownPerm g o) := by
  have hid := (CovW1_K13.findBf_id hf).1
  simp only [lkiOf, moveBf, hf, lastKnownPerm, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.find?_cons, hid, beq_self_eq_true]

/-- THEOREM (122.8): when the object with the counters has left the battlefield, the ability doesn't move
counters (they are gone with it): it puts on the second object the same number of each kind the first had
as it last existed on the battlefield -/
theorem left_puts_same (g : Game) (src tgt : Nat) (z : Zone) (o : GO) (hf : findBf g src = some o) :
    (lkiPut src tgt).run (moveBf g src z) = (EffI.prims src [.plus tgt o.p.plus, .minus tgt o.p.minus]).run (moveBf g src z) := by
  show (EffI.prims src [.plus tgt (((lkiOf (moveBf g src z) src).map (·.plus)).getD 0),
      .minus tgt (((lkiOf (moveBf g src z) src).map (·.minus)).getD 0)]).run (moveBf g src z) = _
  rw [moveBf_lki g src z o hf]; rfl

/-- THEOREM (122.9): an activated ability whose cost sacrifices the object with the counters (sacSelf,
the activation's "sacrifice this" cost) puts on the other object the counts the sacrificed one had -/
theorem sac_cost_puts_same (g : Game) (src tgt : Nat) (o : GO) (z : Zone) (hf : findBf g src = some o)
    (hz : g.costZ src (finZ o) = some z) :
    (lkiPut src tgt).run (sacSelf g src true) = (EffI.prims src [.plus tgt o.p.plus, .minus tgt o.p.minus]).run (sacSelf g src true) := by
  have hl : lkiOf (sacSelf g src true) src = some (lastKnownPerm g o) := by
    simp only [sacSelf, hf, hz]; exact moveBf_lki g src z o hf
  show (EffI.prims src [.plus tgt (((lkiOf (sacSelf g src true) src).map (·.plus)).getD 0),
      .minus tgt (((lkiOf (sacSelf g src true) src).map (·.minus)).getD 0)]).run (sacSelf g src true) = _
  rw [hl]; rfl

end CR.CovSweep_Lki

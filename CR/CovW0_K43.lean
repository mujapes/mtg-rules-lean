import CR.LinkedLoop
/-!
# W0 K43: linked-ability ledger fed by the machine's own exile / create effects
-/
namespace CR.CovW0_K43
open CR CR.Gm CR.GameValid CR.LinkedLoop

/-- 406.6: exile card c with the first ability of pair p of object o; the exiled card (new id,
400.7) is recorded for the second ability -/
def exileWith (o : Nat) (p : Linked.Pair) (c : Nat) : EffI := .bind (.move c .exile) (fun id => record o p id)

/-- 607.2c: create a token with the first ability; the new object is recorded -/
def createWith (o : Nat) (p : Linked.Pair) (tok : SB.Perm) : EffI := .bind (.token tok) (fun id => record o p id)

theorem move_links (c : Nat) (g : Game) : ((EffI.move c .exile).run g).links = g.links := by
  simp only [EffI.run]; split
  · rfl
  · unfold entZ moveFirst; split <;> (try split) <;> rfl

/-- THEOREM (406.6): after "exile ... with this", the second ability refers to exactly the earlier
records and the card's new exile identity -/
theorem exiled_with (o : Nat) (p : Linked.Pair) (c : Nat) (g : Game) :
    refsG o p ((exileWith o p c).run g) = refsG o p g ++ [g.fresh] := by
  simp only [exileWith, EffI.run]
  have hm := move_links c g; simp only [EffI.run] at hm
  rw [refers_after_record]; unfold refsG; rw [hm]

/-- THEOREM (607.2c): after "create ... with this", the second ability refers to the new token -/
theorem created_with (o : Nat) (p : Linked.Pair) (tok : SB.Perm) (g : Game) :
    refsG o p ((createWith o p tok).run g) = refsG o p g ++ [g.fresh] ∧
    ((createWith o p tok).run g).objs = g.objs ++ [tokE g tok] := by
  constructor
  · simp only [createWith, EffI.run]; rw [refers_after_record]; rfl
  · rfl

/-- THEOREM (607.1c): an ability that both does the first part and refers to it is linked to itself:
it uses what it just recorded -/
theorem self_linked (o : Nat) (p : Linked.Pair) (v : Nat) (k : Nat → EffI) (g : Game) :
    (EffI.seq (record o p v) (useChosen o p k)).run g = (k v).run ((record o p v).run g) := by
  simp only [EffI.run, useChosen]
  have h := refers_after_record o p v g
  have hl : (refsG o p ((record o p v).run g)).length ≠ 0 := by rw [h]; simp
  rw [if_neg hl]; simp only [EffI.run, h, List.getLast?_append, List.getLast?_singleton]; rfl
end CR.CovW0_K43

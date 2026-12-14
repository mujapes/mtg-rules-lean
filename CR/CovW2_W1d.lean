import CR.CovR95a
/-!
# W2 warm-up: who may block creatures attacking a battle (310.9c) on the loop's block move

The loop's block move keeps a declared pair (blocker, attacker) only if the blocker is among the
creatures of the defending side of that attacker (blkDef: for a battle, its protector as of now,
GameValidStackP7.protNow, W1c). Quantified over every combat state and declaration.
-/
namespace CR.CovW2_W1d
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (310.9c): a battle's protector may block creatures attacking that battle with creatures they
and, in shared team turns, creatures their teammates control. Every block the loop keeps
against an attacker of battle i is by a creature eligible for its protector’s side -/
theorem battle_blockers (R ctr cpy dest tgt legal X dp B) (s : CC) (b : Nat × Nat)
    (hb : b ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (i p : Nat) (hd : s.dfd b.2 = .battle i) (hp : protNow s.c.ps.s.g s.prot i = some p) :
    ∃ o ∈ s.c.ps.s.g.objs, o.p.id = b.1 ∧ seatAllowed s.c.ps.s.g p o.p.ctrl = true ∧ o.p.isCreature = true := by
  obtain ⟨d, hd', hm⟩ := CovR95a.block_only_own_attackers R ctr cpy dest tgt legal X dp B s b hb
  have hdp : d = p := by
    simp only [blkDef, defOf, hd, hp, Option.some_or] at hd'
    exact (Option.some.inj hd').symm
  subst hdp
  simp only [blockersOf, List.mem_map, List.mem_filter, Bool.and_eq_true] at hm
  obtain ⟨o, ⟨ho, hc⟩, hi⟩ := hm
  exact ⟨o, ho, hi, hc.1.1.1.2, hc.1.1.1.1.2⟩

end CR.CovW2_W1d

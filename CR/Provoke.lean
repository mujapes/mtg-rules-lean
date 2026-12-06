import CR.Require
/-!
# 702.39 provoke: "whenever this attacks, you may have target creature defending player controls
untap and block this creature this combat if able" = a 509.1c blocking requirement (Require.lean)
-/
namespace CR.Prov

/-- a block declaration = list of (blocker, attacker) -/
def provReq (t me : Nat) : List (Nat × Nat) → Bool := fun d => d.contains (t, me)

/-- if the provoked creature can legally block the provoker, every OK declaration has it doing so
(when provoke is the only requirement) -/
theorem must_block (legal : List (Nat × Nat) → Bool) (cands : List (List (Nat × Nat))) (t me : Nat)
    (d e : List (Nat × Nat)) (hd : Req.maxOK legal [provReq t me] cands d = true) (he : e ∈ cands)
    (hl : legal e = true) (hb : e.contains (t, me) = true) : d.contains (t, me) = true := by
  have := Req.all_if_possible legal [provReq t me] cands d e hd he hl (by simp only [Req.count, List.filter_cons, List.filter_nil, provReq, hb, ite_true, List.length_singleton, List.length_cons, List.length_nil])
  revert this; simp only [Req.count, List.filter_cons, List.filter_nil, provReq, List.length_cons, List.length_nil]; by_cases hc : d.contains (t, me) = true <;> simp_all

/-- restrictions still win: if it can't legally block (e.g. flying attacker, no reach), no block is forced -/
theorem cant_forced (legal : List (Nat × Nat) → Bool) (cands : List (List (Nat × Nat))) (t me : Nat) (d : List (Nat × Nat))
    (hd : Req.maxOK legal [provReq t me] cands d = true) : legal d = true := Req.ok_legal _ _ _ _ hd
end CR.Prov

import CR.GameTurn
/-!
# Untap step as a bitmask (fast form for ARM64 `bic`)
Encoding: object k's tapped flag = bit k of T; bit k of U = (on battlefield ∧ ctrl = ap ∧ no stun counter, 122.1d).
Theorem: bit k of `T &&& ~~~U` is exactly object k's tapped flag after the 502.3 untap step.
So the hand ARM64 `bic v2, v2, v1` computes the spec, for any game with ≤ 128 objects.
-/
namespace CR.Gm

def untapBit (ap : Nat) (o : GO) : Bool := onBf o && o.p.ctrl == ap && !o.p.ctrs.contains SB.CK.stun

theorem untapGO_tapped (ap : Nat) (o : GO) :
    (untapGO ap o).p.tapped = (o.p.tapped && !untapBit ap o) := by
  unfold untapGO untapBit
  cases hb : onBf o <;> by_cases hc : o.p.ctrl = ap <;> cases ht : o.p.tapped <;>
    cases hs : o.p.ctrs.contains SB.CK.stun <;> simp [hc, ht, hs]

theorem untap_mask (ap : Nat) (g : Game) (T U : BitVec 128) (k : Nat) (o : GO)
    (hlt : k < 128) (hk : g.objs[k]? = some o)
    (hT : T.getLsbD k = o.p.tapped) (hU : U.getLsbD k = untapBit ap o) :
    (T &&& ~~~U).getLsbD k = ((untapStepG ap g).objs[k]?.map (·.p.tapped)).getD false := by
  have hT2 : T[k] = o.p.tapped := by rw [← BitVec.getLsbD_eq_getElem]; exact hT
  have hU2 : U[k] = untapBit ap o := by rw [← BitVec.getLsbD_eq_getElem]; exact hU
  simp [untapStepG, hk, untapGO_tapped, hT2, hU2, hlt]

end CR.Gm

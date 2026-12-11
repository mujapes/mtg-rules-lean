import CR.CovW2_K22
/-!
# W2c K04: unpayable costs (118.6) on the cast input

W2c hub pass: `Rules.noMC nm` = card nm has no mana cost; the cast input's gate (castGate) refuses a
cast of such a card for its mana cost, unless an alternative cost is chosen, a permission names the
cost or lets it be cast without paying its mana cost, or it is cast face down. Quantified over every
rules record, loop state and input.
-/
namespace CR.CovW2c_K04
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (118.6, 202.1b): an object with no mana cost (an unpayable cost) can't be cast for its mana
cost: the attempt is legal but nothing happens (the loop state is unchanged) -/
theorem unpayable (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hn : R.noMC o.p.name = true) (hfr : frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg none adds dv false) = s :=
  CovW2_K22.gate_refused R ctr cpy dest tgt legal X a s i md x tg none adds dv false o hd hf (by simp [castGate, hn, hfr])

/-- THEOREM (118.6a): if an alternative cost is applied to an unpayable cost (an alternative cost chosen,
a permission to cast it without paying its mana cost or for a named cost, or casting it face down), the
unpayable mana cost no longer stops the cast: the gate's condition on it holds -/
theorem unpayable_alt (R : Rules) (nm : Nat) (alt : Option Nat) (fr : Bool) (h : alt.isSome = true ∨ fr = true) :
    (!R.noMC nm || alt.isSome || fr) = true := by
  rcases h with h | h <;> simp [h]

/-- THEOREM (118.6a): ... while additional costs or cost increases imposed on it do not make it payable:
with no alternative cost the gate refuses it whatever additional costs are chosen -/
theorem unpayable_adds (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (adds : List Nat) dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hn : R.noMC o.p.name = true) (hfr : frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = false) :
    ∀ adds' : List Nat, fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg none adds' dv false) = s :=
  fun adds' => unpayable R ctr cpy dest tgt legal X a s i md x tg adds' dv o hd hf hn hfr

end CR.CovW2c_K04

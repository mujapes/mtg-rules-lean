import CR.KwBargain
/-!
# 702.33 kicker (and the "used/paid" reading of optional additional costs) on the loop (R31)

Kicker costs are card data entries of `Rules.adds nm` (601.2b optional additional costs, each at
most once); castC adds the chosen ones to the total cost (GameValidAllP4.costA: costPlus fold) and
records them (Game.addp, s.kicks), and the resolving effect gets the chosen list (Rules.effMX ... adds).
* 702.33a "Kicker [cost]": cost_two_kickers / cost_kicked: the total is the base plus every chosen
  kicker cost
* 702.33b "Kicker [cost 1] and/or [cost 2]" = two kicker entries chosen independently: kick_both
* 702.33e/f "if it was kicked" / "kicked with its [A] kicker": `kickedWith adds A` read by the
  resolving effect (`kickE`), on the permanent through the stack->battlefield link (KwAddPaid.permPaid)
* 702.194b teamwork "cast using teamwork" is the same reading of its additional cost entry
-/
namespace CR.KwKicker
open CR CR.Gm CR.GameValid CR.GameValidAll CR.KwAddPaid

/-- 702.33e/f: the spell was kicked with its kicker A (A = index among the card's additional costs) -/
def kickedWith (adds : List Nat) (A : Nat) : Bool := adds.contains A

/-- 702.33e: "if it was kicked [with A], yes; otherwise no" in the resolving effect (effMX gets adds) -/
def kickE (A : Nat) (yes no : EffI) (adds : List Nat) : EffI := if kickedWith adds A then yes else no

theorem kickE_yes (A yes no adds) (h : A ∈ adds) : kickE A yes no adds = yes := by
  simp [kickE, kickedWith, h]

theorem kickE_no (A yes no adds) (h : A ∉ adds) : kickE A yes no adds = no := by
  simp [kickE, kickedWith, h]

/-- THEOREM (702.33a/601.2f): the total cost with no kicker chosen is the mana cost -/
theorem cost_unkicked (R : Rules) (nm : Nat) : costA R nm none [] nm = R.cost nm := by
  simp [costA]

/-- THEOREM (702.33a/601.2f): one kicker chosen: base + that kicker cost -/
theorem cost_kicked (R : Rules) (nm A : Nat) (k : Cost) (hk : (R.adds nm)[A]? = some k) :
    costA R nm none [A] nm = costPlus (R.cost nm) k := by
  simp [costA, List.getD, hk]

/-- THEOREM (702.33b): kicker 1 and kicker 2 both chosen: base + both, each once -/
theorem kick_both (R : Rules) (nm : Nat) (k1 k2 : Cost) (h1 : (R.adds nm)[0]? = some k1) (h2 : (R.adds nm)[1]? = some k2) :
    costA R nm none [0, 1] nm = costPlus (costPlus (R.cost nm) k1) k2 := by
  simp [costA, List.getD, h1, h2]

/-- 702.33e on a permanent (and 702.194b "using teamwork"): kicked with A, read through the link -/
def permKicked (g : Game) (n A : Nat) : Bool := permPaid g n A

theorem permKicked_iff (g : Game) (n A t : Nat) (h : spellOfPerm g n = some t) :
    permKicked g n A = kickedWith (addPaid g t) A := by
  simp [permKicked, kickedWith, permPaid_iff g n A t h]

end CR.KwKicker

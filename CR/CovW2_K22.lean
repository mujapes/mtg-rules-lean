import CR.KwAltPaid
import CR.KwR100b
/-!
# W2 K22: cost keywords through the cast input's ONE coupling gate (Rules.mOK) and split second

W2 hub pass (GameValidAllP4): the cast input `castC` ends its legality check with
`castGate R g pos nm md alt adds = !ssOn g && R.mOK nm md alt adds && R.castWhen nm pos g` (W2b: the card's timing window, see CovW2b_K03):
* `R.mOK` couples the MODE chosen (with its own target count, Rules.ntg, and its own effect,
  Rules.effMX) to the COST choices (alternative cost alt, additional costs adds). Every "if this spell
  was kicked / bargained / its gift was promised / teamwork was used / its awaken or overload cost was
  paid" variant of a spell's text is a mode of the card whose availability is a function of the cost
  choices; every "mode with a cost" (700.2h, entwine, escalate) is a mode that requires additional costs.
* `ssOn g`: a spell with split second is on the stack (702.61a).

General theorems (quantified over every rules record, loop state and input):
* `gate_refused`: a cast whose gate fails does nothing at all.
* `paidVariant` (one parameter: which cost choice is "paid") and `needs` (which additional costs a
  mode requires) are the two card-data shapes; `variant_needs_paid`, `plain_needs_unpaid`,
  `needs_refused` are the loop facts. Each keyword below is an instance with its own parameter.
-/
namespace CR.CovW2_K22
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- SCHEMA (601.2b-c with the W2 gate): a cast whose cost/mode coupling fails, or made while a spell
with split second is on the stack, does nothing: the loop state is unchanged -/
theorem gate_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : castGate R s.cc.c.ps.s.g s.pos o.p.name md alt adds (frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i || fd) = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  have hc' : castGate (ckR R o) s.cc.c.ps.s.g s.pos o.p.name md alt adds (frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i || fd) = false := hc
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, hc', Bool.and_false, Bool.false_and]

/-- the gate with no split second on the stack is the card data's coupling -/
theorem gate_eq (R : Rules) (g : Game) (pos : TurnPos) (nm md : Nat) (alt : Option Nat) (adds : List Nat) (fr : Bool) (hs : ssOn g = false) :
    castGate R g pos nm md alt adds fr = (R.mOK nm md alt adds && R.castWhen nm pos g && (!R.noMC nm || alt.isSome || fr)) := by
  simp [castGate, hs]

/-- SCHEMA (601.2c with 601.2b): a cast whose mode is not available with the costs chosen does nothing -/
theorem mode_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hm : R.mOK o.p.name md alt adds = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s :=
  gate_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [castGate, hm])

/-! ## card-data shape 1: the "paid" variant of the text (odd modes) vs the plain text (even modes) -/

/-- mode md is the variant of the text that exists only when the cost choice p holds (odd md), or the
text without it (even md) -/
def paidVariant (p : Option Nat → List Nat → Bool) (md : Nat) (alt : Option Nat) (adds : List Nat) : Bool :=
  (md % 2 == 1) == p alt adds

/-- SCHEMA: the paid variant (with its targets) can't be chosen without the payment -/
theorem variant_needs_paid (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (p : Option Nat → List Nat → Bool) (hR : R.mOK o.p.name = paidVariant p)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hodd : md % 2 = 1) (hp : p alt adds = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s :=
  mode_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, paidVariant, hodd, hp])

/-- SCHEMA: when the payment is made, the plain text (without those targets) can't be chosen: the spell
is cast as the paid variant -/
theorem plain_needs_unpaid (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (p : Option Nat → List Nat → Bool) (hR : R.mOK o.p.name = paidVariant p)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hev : md % 2 = 0) (hp : p alt adds = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s :=
  mode_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [hR, paidVariant, hev, hp])

/-- the payment conditions of the keywords (their own parameter: the index of the cost in the card's
list of additional costs (Rules.adds, ckR) or of alternative costs (Rules.alts)) -/
def addPaidP (j : Nat) : Option Nat → List Nat → Bool := fun _ adds => adds.contains j
def altPaidP (j : Nat) : Option Nat → List Nat → Bool := fun alt _ => alt == some j

/-- THEOREM (702.33g): kicker j: the targets of the "if kicked" part are chosen only if the spell is
kicked (the kicked variant can't be cast unkicked, and a kicked spell is not cast without them) -/
theorem kicker_targets (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (j : Nat)
    (hR : R.mOK o.p.name = paidVariant (addPaidP j))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (md % 2 = 1 → j ∉ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (md % 2 = 0 → j ∈ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) :=
  ⟨fun h1 h2 => variant_needs_paid R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o _ hR hd hf h1 (by simp [addPaidP, h2]),
   fun h1 h2 => plain_needs_unpaid R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o _ hR hd hf h1 (by simp [addPaidP, h2])⟩

/-- THEOREM (702.113b): awaken (alternative cost j): the land target is chosen only if the awaken
cost was paid -/
theorem awaken_target (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (j : Nat)
    (hR : R.mOK o.p.name = paidVariant (altPaidP j))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (md % 2 = 1 → alt ≠ some j → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (md % 2 = 0 → alt = some j → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) :=
  ⟨fun h1 h2 => variant_needs_paid R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o _ hR hd hf h1 (by simp [altPaidP, h2]),
   fun h1 h2 => plain_needs_unpaid R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o _ hR hd hf h1 (by simp [altPaidP, h2])⟩

/-- THEOREM (702.166d): bargain (additional cost j): targets of the "if bargained" part only if bargained -/
theorem bargain_targets (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (j : Nat)
    (hR : R.mOK o.p.name = paidVariant (addPaidP j))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (md % 2 = 1 → j ∉ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (md % 2 = 0 → j ∈ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) :=
  kicker_targets R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o j hR hd hf

/-- THEOREM (702.174m): gift (additional cost j, its promise): targets of the "if the gift was promised"
part only if it was promised -/
theorem gift_targets (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (j : Nat)
    (hR : R.mOK o.p.name = paidVariant (addPaidP j))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (md % 2 = 1 → j ∉ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (md % 2 = 0 → j ∈ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) :=
  kicker_targets R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o j hR hd hf

/-- THEOREM (702.194c): teamwork (additional cost j): targets of the "if teamwork was used" part only then -/
theorem teamwork_targets (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (j : Nat)
    (hR : R.mOK o.p.name = paidVariant (addPaidP j))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (md % 2 = 1 → j ∉ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (md % 2 = 0 → j ∈ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) :=
  kicker_targets R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o j hR hd hf

/-- THEOREM (702.96b): overload (alternative cost j): when the overload cost is paid the spell is cast as
its overloaded text, whose target count (card data: Rules.ntg of the odd modes) is 0, so a cast naming
any target is refused; an overloaded variant is never cast without paying overload -/
theorem overload_no_targets (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (j : Nat)
    (hR : R.mOK o.p.name = paidVariant (altPaidP j))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (halt : alt = some j) :
    md % 2 = 0 → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s :=
  fun h1 => plain_needs_unpaid R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o _ hR hd hf h1 (by simp [altPaidP, halt])

/-! ## card-data shape 2: modes that require additional costs -/

/-- mode md requires the additional costs `req md` (indices into the card's additional costs) -/
def needs (req : Nat → List Nat) (md : Nat) (_alt : Option Nat) (adds : List Nat) : Bool :=
  (req md).all adds.contains

/-- SCHEMA (700.2h): a mode whose required cost is not among the costs chosen can't be chosen -/
theorem needs_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (req : Nat → List Nat) (hR : R.mOK o.p.name = needs req)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (j : Nat) (hj : j ∈ req md) (hn : j ∉ adds) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  apply mode_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf
  rw [hR]; unfold needs
  rw [List.all_eq_false]; exact ⟨j, hj, by simp [hn]⟩

/-- SCHEMA (700.2h, 601.2f): with every required cost chosen the gate passes (it adds no other condition) -/
theorem needs_ok (req : Nat → List Nat) (md : Nat) (alt : Option Nat) (adds : List Nat) (h : ∀ j ∈ req md, j ∈ adds) :
    needs req md alt adds = true := by
  unfold needs; rw [List.all_eq_true]; intro j hj; simp [h j hj]

/-- THEOREM (700.2h): a mode with a cost (additional cost c md of the card): choosing the mode without
paying its cost does nothing; several such modes chosen (one mode index standing for the combination)
require every one of their costs -/
theorem mode_cost (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (req : Nat → List Nat) (hR : R.mOK o.p.name = needs req)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hn : ¬ ∀ j ∈ req md, j ∈ adds) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  apply mode_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf
  rw [hR]; unfold needs
  cases h : (req md).all adds.contains
  · rfl
  · exfalso; apply hn; intro j hj; rw [List.all_eq_true] at h; simpa using h j hj

/-- entwine with additional cost e: the "all modes" mode index allI requires e -/
def entwineReq (allI e : Nat) : Nat → List Nat := fun md => if md = allI then [e] else []

/-- THEOREM (702.42a): entwine: all modes may be chosen only by paying the entwine cost; the other
modes need no entwine payment -/
theorem entwine_all (R ctr cpy dest tgt legal X a) (s : FC) (i x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (allI e : Nat) (hR : R.mOK o.p.name = needs (entwineReq allI e))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hn : e ∉ adds) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i allI x tg alt adds dv fd) = s ∧
    ∀ md, md ≠ allI → needs (entwineReq allI e) md alt adds = true :=
  ⟨needs_refused R ctr cpy dest tgt legal X a s i allI x tg alt adds dv fd o _ hR hd hf e (by simp [entwineReq]) hn,
   fun md h => needs_ok _ md alt adds (by simp [entwineReq, h])⟩

/-- escalate: the card lists its escalate cost paid once, twice, ... as additional costs esc 0, esc 1, ...;
the mode index md stands for a choice of k md modes, which requires the escalate cost (k md - 1) times -/
def escReq (k : Nat → Nat) (esc : Nat → Nat) : Nat → List Nat := fun md => if 1 < k md then [esc (k md - 2)] else []

/-- THEOREM (702.120a): escalate: a choice of more than one mode requires the escalate cost once for each
mode beyond the first; one mode requires none -/
theorem escalate_beyond_first (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (k esc : Nat → Nat) (hR : R.mOK o.p.name = needs (escReq k esc))
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o) :
    (1 < k md → esc (k md - 2) ∉ adds → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (k md ≤ 1 → needs (escReq k esc) md alt adds = true) :=
  ⟨fun h1 h2 => needs_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o _ hR hd hf _ (by simp [escReq, h1]) h2,
   fun h => needs_ok _ md alt adds (by simp [escReq, Nat.not_lt.mpr h])⟩

/-! ## split second (702.61) -/

/-- THEOREM (702.61a): while a spell with split second is on the stack, no spell is cast through the
cast input: the loop state is unchanged -/
theorem ss_no_cast (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hs : ssOn s.cc.c.ps.s.g = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s :=
  gate_refused R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by simp [castGate, hs])

/-- THEOREM (702.61a): ... nor through the plain cast move, and no ability that is not a mana ability is
activated -/
theorem ss_no_act (R ctr cpy dest tgt legal X a) (s : FC) (mv : Move) (tg : Option (List Tgt))
    (hd : s.cc.c.ps.stepDone = false) (hs : ssOn s.cc.c.ps.s.g = true)
    (hm : (∃ pl i, mv = .cast pl i) ∨ (∃ pl src k cs, mv = .act pl src k cs)) :
    fcstep R ctr cpy dest tgt legal X a s (.m mv tg) = s := by
  have hb : actBlocked R s mv = true := by
    rcases hm with ⟨pl, i, rfl⟩ | ⟨pl, src, k, cs, rfl⟩
    · simp [actBlocked, hs]
    · simp [actBlocked, hs]
  simp [fcstep, hd, hb]

/-- THEOREM (702.61b): mana abilities and passing are not blocked by split second (the limit check of
the move input never refuses them), and the special-action inputs do not read it -/
theorem ss_mana_ok (R : Rules) (s : FC) (pl src k : Nat) (paying : Bool) :
    actBlocked R s (.mana pl src k paying) = false ∧ actBlocked R s .pass = false := ⟨rfl, rfl⟩

/-- THEOREM (702.61c): several instances of split second are one flag bit: an object with it twice is
exactly an object with it once -/
theorem ss_redundant (p : SB.Perm) : (p.kw ||| 2 ^ ssFlag) ||| 2 ^ ssFlag = p.kw ||| 2 ^ ssFlag := by
  rw [Nat.or_assoc, Nat.or_self]

end CR.CovW2_K22

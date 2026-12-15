import CR.DeclGate
import CR.Casting
import CR.CostMod
/-!
# 508.1h-j / 509.1d-f: costs to attack and to block (GAPS 295)
Cards like Ghostly Prison put a cost on attacking. The active player totals the cost of the
declared attack (508.1h), may make mana first (508.1i: the loop already takes mana abilities at
any input), and pays it (508.1j) from their pool; a declaration that can't be paid is illegal
(nothing happens; declare again). Same for blocks (509.1d-f, the defending player pays).
-/
namespace CR.CostGate
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain CR.DeclGate

structure CRules where
  D : DRules := {}
  aCost : FC → ADecl → Cost := fun _ _ => ⟨{}, 0, 0, {}⟩   -- 508.1h total cost of this attack
  bCost : FC → BDecl → Cost := fun _ _ => ⟨{}, 0, 0, {}⟩   -- 509.1d total cost of this block
  bPayer : FC → Nat := fun _ => 0              -- the defending player who pays

/-- Compute the total mana cost of a proposal from the individual
costs imposed by applicable effects. -/
def withCostComponents (C : CRules) (attackCosts : FC → ADecl → List Cost)
    (blockCosts : FC → BDecl → List Cost) : CRules :=
  { C with
    aCost := fun s attacks => (attackCosts s attacks).foldl Cost.add (C.aCost s attacks)
    bCost := fun s blocks => (blockCosts s blocks).foldl Cost.add (C.bCost s blocks) }

def poolOf (s : FC) (pl : Nat) : Mana := s.cc.c.pools.getD pl {}

def setPool (s : FC) (pl : Nat) (m : Mana) (snowSpent : Nat := 0) : FC :=
  { s with
    cc.c.pools := s.cc.c.pools.set pl m
    cc.c.snow := fun player =>
      if player == pl then snowIn s.cc.c pl - snowSpent else s.cc.c.snow player }

/-- who pays and how much for input i (none: nothing to pay) -/
def costOf (C : CRules) (s : FC) : FIn → Option (Nat × Cost)
  | .attack as => some (s.pos.active, C.aCost s as)
  | .block B => some (C.bPayer s, C.bCost s B)
  | _ => none

/-- the pool after paying, if the cost can be paid -/
def paid (C : CRules) (s : FC) (i : FIn) : Option (Option (Nat × Mana × Nat)) :=
  match costOf C s i with
  | none => some none
  | some (pl, k) => (payS s.cc.c pl k).map (fun m => some (pl, m, k.snowS))

/-- A paid declaration must be actionable in the current combat window.
Check the same combat proposal predicates as the game step before
deducting any mana. -/
def canPayDeclaration (n : Nat) (s : FC) : FIn → Bool
  | .attack attacks =>
    !gameOver n s && !out s && !needProt s && !waitF s && !s.cc.c.ps.stepDone &&
      s.pos.step == .attackers && attackProposalOK n s attacks
  | .block blocks =>
    !gameOver n s && !out s && !needProt s && !waitF s && !s.cc.c.ps.stepDone &&
      s.pos.step == .blockers && blockProposalOK s.cc blocks
  | _ => true

section run
variable (C : CRules) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- 508.1j: pay, then the declaration takes effect; unpayable or gated-out: nothing happens -/
def cstep (s : FC) (i : FIn) : FC :=
  if gate C.D s i && canPayDeclaration R.table.n s i then
    match paid C s i with
    | none => s
    | some none => lstep R ctr cpy dest tgt legal X a s i
    | some (some (pl, m, snowSpent)) => lstep R ctr cpy dest tgt legal X a (setPool s pl m snowSpent) i
  else s

def crun (is : List FIn) (s : FC) : FC := is.foldl (cstep C R ctr cpy dest tgt legal X a) s
end run

/-- Proposed declarations keep their quoted cost while the payer
activates mana abilities. Nothing has been declared yet. -/
structure DeclarationPayment where
  private mk ::
  game : FC
  declaration : FIn
  payer : Nat
  cost : Cost

def quote (C : CRules) (R : Rules) (s : FC) (input : FIn) : Option DeclarationPayment :=
  if gate C.D s input && canPayDeclaration R.table.n s input then
    (costOf C s input).map (fun (payer, cost) => ⟨s, input, payer, cost⟩)
  else none

/-- Each offered attack cost may be selected by its index. The same
offer cannot be charged twice and a missing offer invalidates the choice. -/
def chosenAttackCosts (offers : List Cost) (selected : List Nat) : Option (List Cost) :=
  if selected.Nodup then selected.mapM (fun index => offers[index]?) else none

def quoteAttack (C : CRules) (R : Rules) (s : FC) (attacks : ADecl)
    (offers : List Cost) (selected : List Nat) : Option DeclarationPayment := do
  let optional ← chosenAttackCosts offers selected
  quote (withCostComponents C (fun _ _ => optional) (fun _ _ => [])) R s (.attack attacks)

theorem quoteAttack_rejects_repeated_offer (C : CRules) (R : Rules) (s : FC) (attacks : ADecl)
    (offers : List Cost) (selected : List Nat) (repeated : ¬ selected.Nodup) :
    quoteAttack C R s attacks offers selected = none := by
  simp [quoteAttack, chosenAttackCosts, repeated]

/-- Use the paying-a-cost permission for this payer only. The mana
ability resolves directly, without granting priority or using the stack. -/
def fund (R : Rules) (payment : DeclarationPayment) (source ability : Nat) : DeclarationPayment :=
  let game := payment.game.cc.c.ps.s.g
  if moveCostProhibited R game (.mana payment.payer source ability true) then payment
  else
    let funded := Move.apply R (.mana payment.payer source ability true) payment.game.cc.c
    { payment with game.cc.c := funded }

def finish (C : CRules) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)
    (payment : DeclarationPayment) : Option FC :=
  let s := payment.game
  if gate C.D s payment.declaration && canPayDeclaration R.table.n s payment.declaration then
    (payS s.cc.c payment.payer payment.cost).map fun pool =>
      lstep R ctr cpy dest tgt legal X a (setPool s payment.payer pool payment.cost.snowS) payment.declaration
  else none

theorem quote_locks_initial_cost (C : CRules) (R : Rules) (s : FC) (input : FIn)
    (payment : DeclarationPayment) (quoted : quote C R s input = some payment) :
    payment.game = s ∧ payment.declaration = input ∧
      costOf C s input = some (payment.payer, payment.cost) := by
  unfold quote at quoted
  split at quoted
  · cases h : costOf C s input with
    | none => simp [h] at quoted
    | some entry =>
      obtain ⟨payer, cost⟩ := entry
      simp [h] at quoted
      subst payment
      exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem quoteAttack_locks_selected_costs (C : CRules) (R : Rules) (s : FC) (attacks : ADecl)
    (offers : List Cost) (selected : List Nat) (optional : List Cost)
    (payment : DeclarationPayment) (selectedOK : chosenAttackCosts offers selected = some optional)
    (quoted : quoteAttack C R s attacks offers selected = some payment) :
    payment.cost = optional.foldl Cost.add (C.aCost s attacks) := by
  let withOptional := withCostComponents C (fun _ _ => optional) (fun _ _ => [])
  have locked : quote withOptional R s (.attack attacks) = some payment := by
    simpa [quoteAttack, selectedOK, withOptional] using quoted
  have initial := (quote_locks_initial_cost withOptional R s (.attack attacks) payment locked).2.2
  exact (congrArg Prod.snd (Option.some.inj initial)).symm

theorem fund_locks_cost (R : Rules) (payment : DeclarationPayment) (source ability : Nat) :
    let funded := fund R payment source ability
    funded.cost = payment.cost ∧ funded.payer = payment.payer ∧
      funded.game.cc.c.ps.holder = payment.game.cc.c.ps.holder ∧
        funded.game.cc.c.ps.s.stack = payment.game.cc.c.ps.s.stack := by
  unfold fund Move.apply activateMana
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem finish_requires_full_cost (C : CRules) (R ctr cpy dest tgt legal X a)
    (payment : DeclarationPayment)
    (unpaid : payS payment.game.cc.c payment.payer payment.cost = none) :
    finish C R ctr cpy dest tgt legal X a payment = none := by
  unfold finish
  dsimp only
  split
  · simp [unpaid]
  · rfl

theorem finish_applies_paid_declaration (C : CRules) (R ctr cpy dest tgt legal X a)
    (payment : DeclarationPayment) (result : FC)
    (completed : finish C R ctr cpy dest tgt legal X a payment = some result) :
    ∃ pool, payS payment.game.cc.c payment.payer payment.cost = some pool ∧
      result = lstep R ctr cpy dest tgt legal X a
        (setPool payment.game payment.payer pool payment.cost.snowS) payment.declaration := by
  unfold finish at completed
  dsimp only at completed
  split at completed
  · cases paid : payS payment.game.cc.c payment.payer payment.cost with
    | none => simp [paid] at completed
    | some pool =>
      simp [paid] at completed
      exact ⟨pool, rfl, completed.symm⟩
  · contradiction

theorem setPool_ok (n : Nat) (s : FC) (pl : Nat) (m : Mana) (snowSpent : Nat)
    (h : GameOK n s) : GameOK n (setPool s pl m snowSpent) := h

theorem lstep_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (i : FIn) (h : GameOK R.table.n s) :
    GameOK R.table.n (lstep R ctr cpy dest tgt legal X a s i) :=
  lrun_ok R hR X hX ctr cpy dest tgt legal a [i] s h

/-- THEOREM: with attack/block costs, every whole-game invariant still holds -/
theorem cost_game_ok (C : CRules) (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), GameOK R.table.n s → GameOK R.table.n (crun C R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => by
    simp only [crun, List.foldl_cons]
    apply cost_game_ok C R hR X hX ctr cpy dest tgt legal a is
    unfold cstep; split
    · split
      · exact h
      · exact lstep_ok R hR X hX ctr cpy dest tgt legal a s i h
      · exact lstep_ok R hR X hX ctr cpy dest tgt legal a _ i (setPool_ok _ s _ _ _ h)
    · exact h

/-- A proposal that cannot be applied never deducts its quoted cost. -/
theorem illegal_declaration_keeps_pool (C : CRules) (R ctr cpy dest tgt legal X a)
    (s : FC) (i : FIn) (illegal : canPayDeclaration R.table.n s i = false) :
    cstep C R ctr cpy dest tgt legal X a s i = s := by
  simp [cstep, illegal]

/-- THEOREM (508.1h/j): an attack whose cost the active player can't pay changes nothing -/
theorem unpaid_attack (C : CRules) (R ctr cpy dest tgt legal X a) (s : FC) (as : ADecl)
    (h : payS s.cc.c s.pos.active (C.aCost s as) = none) :
    cstep C R ctr cpy dest tgt legal X a s (.attack as) = s := by
  unfold cstep; split
  · simp [paid, costOf, h]
  · rfl

/-- 509.1f: a block declaration that cannot be paid in full changes
neither the defending player's pool nor the declared blockers. -/
theorem unpaid_block (C : CRules) (R ctr cpy dest tgt legal X a) (s : FC) (bs : BDecl)
    (h : payS s.cc.c (C.bPayer s) (C.bCost s bs) = none) :
    cstep C R ctr cpy dest tgt legal X a s (.block bs) = s := by
  unfold cstep
  split
  · simp [paid, costOf, h]
  · rfl

end CR.CostGate

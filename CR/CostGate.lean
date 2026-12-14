import CR.DeclGate
import CR.Casting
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

def poolOf (s : FC) (pl : Nat) : Mana := s.cc.c.pools.getD pl {}

def setPool (s : FC) (pl : Nat) (m : Mana) : FC :=
  { s with cc := { s.cc with c := { s.cc.c with pools := s.cc.c.pools.set pl m } } }

/-- who pays and how much for input i (none: nothing to pay) -/
def costOf (C : CRules) (s : FC) : FIn → Option (Nat × Cost)
  | .attack as => some (s.pos.active, C.aCost s as)
  | .block B => some (C.bPayer s, C.bCost s B)
  | _ => none

/-- the pool after paying, if the cost can be paid -/
def paid (C : CRules) (s : FC) (i : FIn) : Option (Option (Nat × Mana)) :=
  match costOf C s i with
  | none => some none
  | some (pl, k) => (CR.pay (poolOf s pl) k).map (fun m => some (pl, m))

section run
variable (C : CRules) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- 508.1j: pay, then the declaration takes effect; unpayable or gated-out: nothing happens -/
def cstep (s : FC) (i : FIn) : FC :=
  if gate C.D s i then
    match paid C s i with
    | none => s
    | some none => lstep R ctr cpy dest tgt legal X a s i
    | some (some (pl, m)) => lstep R ctr cpy dest tgt legal X a (setPool s pl m) i
  else s

def crun (is : List FIn) (s : FC) : FC := is.foldl (cstep C R ctr cpy dest tgt legal X a) s
end run

theorem setPool_ok (n : Nat) (s : FC) (pl : Nat) (m : Mana) (h : GameOK n s) : GameOK n (setPool s pl m) := h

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
      · exact lstep_ok R hR X hX ctr cpy dest tgt legal a _ i (setPool_ok _ s _ _ h)
    · exact h

/-- THEOREM (508.1h/j): an attack whose cost the active player can't pay changes nothing -/
theorem unpaid_attack (C : CRules) (R ctr cpy dest tgt legal X a) (s : FC) (as : ADecl)
    (h : CR.pay (poolOf s s.pos.active) (C.aCost s as) = none) :
    cstep C R ctr cpy dest tgt legal X a s (.attack as) = s := by
  unfold cstep; split
  · simp [paid, costOf, h]
  · rfl

/-- 509.1f: a block declaration that cannot be paid in full changes
neither the defending player's pool nor the declared blockers. -/
theorem unpaid_block (C : CRules) (R ctr cpy dest tgt legal X a) (s : FC) (bs : BDecl)
    (h : CR.pay (poolOf s (C.bPayer s)) (C.bCost s bs) = none) :
    cstep C R ctr cpy dest tgt legal X a s (.block bs) = s := by
  unfold cstep
  split
  · simp [paid, costOf, h]
  · rfl

end CR.CostGate

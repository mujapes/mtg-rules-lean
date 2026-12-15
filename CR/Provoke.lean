import CR.CovW3_K21h
import CR.DeclGate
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

open CR CR.Gm CR.GameValid CR.GameValidAll CR.DeclGate CR.CovW3_K21h

def fProvoke : Nat := 251
def provokeTag : Nat := 144

private def provokedDefender (view : GV) : ATgt → Option Nat
  | .pl player => some player
  | .pw walker =>
    (view.objs.find? (fun o => onBf o && o.p.id == walker)).map (·.p.ctrl)
  | .battle _ => none

/-- The attack receipt identifies the subject's defending player. -/
def provokeT : KT where
  flag := fProvoke
  pat := fun view object _ event => match event with
    | .creatureAttacksTarget attacker _ target =>
      if attacker == object.p.id then provokedDefender view target else none
    | _ => none

def provokeTarget (defender : Nat) (g : Game) : Tgt → Bool
  | .obj id => (findBf g id).any fun creature =>
      let now := UNow.uNow g.tbase g creature id
      !(g.out.any (·.1 == id)) && now.ty.cre && now.ctrl == defender
  | .pl _ => false

private def combatMark (g : Game) : Nat :=
  ((g.evs.zipIdx.filter fun x => match x.1 with
    | .begin 4 _ => true
    | _ => false).getLast?.map fun x => x.2 + 1).getD 0

def recordProvoke (source target : Nat) (g : Game) : Game :=
  { g with ext := fun tag =>
      if tag = provokeTag then (g.ext tag) ++ [[(source : Int), (target : Int), (combatMark g : Int)]]
      else g.ext tag }

def provokeE (key : Nat × Nat) (choice : Nat) : EffI :=
  .look (fun g => if g.picks (ktC key, choice) == 0 then 0 else
    match g.cur with
    | some (_, .obj target :: _) => if provokeTarget (ktX key) g (.obj target) then target + 1 else 0
    | _ => 0) fun
    | 0 => .prims 0 []
    | target + 1 =>
      .seq (.book (recordProvoke key.1 target) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
        (.tap target false)

def provokeRequirements (g : Game) : List (BDecl → Bool) :=
  (g.ext provokeTag).filterMap fun
    | [attacker, blocker, combat] =>
      if combat == (combatMark g : Int) then some (provReq blocker.toNat attacker.toNat) else none
    | _ => none

/-- Combine the requirements with the declaration's existing restrictions
and with the ordinary block-input legality check. -/
def withProvokeRequirements (rules : DRules) : DRules :=
  { rules with
    bReqs := fun s => rules.bReqs s ++ provokeRequirements s.cc.c.ps.s.g,
    bRestr := fun s blocks => rules.bRestr s blocks && blockProposalOK s.cc blocks }

theorem provoke_recorded (source target : Nat) (g : Game) :
    provokeRequirements (recordProvoke source target g) =
      provokeRequirements g ++ [provReq target source] := by
  simp [provokeRequirements, recordProvoke, combatMark, List.filterMap_append]

end CR.Prov

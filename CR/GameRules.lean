import CR.DeclGate
import CR.CastGate
/-!
# One whole-game loop with every gate: declarations (508.1c/d, 509.1b/c), casting permissions and
# prohibitions (101.2, 601.3, 702.8a), real-phase sorcery timing (307.1, GAPS 254)

`rstep` = an input passes the declaration gate AND the casting gate, then runs one game step under
the rules in force in that state (`CastGate.rulesAt`); otherwise nothing changes.

THEOREMS
* `rrun_ok` / `rules_game_ok` : every whole-game invariant (`GameMain.GameOK`) holds, from a fresh
                                game, for every input sequence, every set of restrictions,
                                requirements, permissions and prohibitions;
* `rstep_decl` / `rstep_cast` : agreement with the individual gates, accounting for an implicit
                                empty declaration;
* `refused_nothing`           : an input either gate refuses changes nothing;
* `pass_needs_declaration`    : GAPS 258, passing does not skip a required declaration;
* `pass_or_declare`           : ... and never deadlocks.
-/
namespace CR.GameRules
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain
open CR.DeclGate CR.CastGate

/-- 508.1/509.1 GAPS 258: the declaration is not optional. Passing priority in the declare
attackers (blockers) step with nothing declared counts as declaring no attackers (blockers), so
it must pass the gate too: a creature that must attack can't be kept home by simply passing.
If no declaration at all passes the gate, passing stays possible (no deadlock). -/
def passOK (D : DRules) (s : FC) : FIn → Bool
  | .m .pass _ =>
    if s.pos.step == .attackers && !s.cc.attacksDeclared then
      gate D s (.attack []) || !(atkCands D s).any (fun d => gate D s (.attack d))
    else if s.pos.step == .blockers && !s.cc.blocksDeclared && s.cc.blk.isEmpty then
      gate D s (.block []) || !(blkCands s).any (fun d => gate D s (.block d))
    else true
  | _ => true

/-- Done by Codex (508.1/509.1/509.3g). A pass before the relevant declaration acts as the
empty declaration when it is legal. The declaration's triggers go on the stack before
a later input can pass priority. The deadlock escape in passOK is still available
when the gate admits no declaration. -/
def declareOnPass (D : DRules) (s : FC) (i : FIn) : FIn :=
  match i with
  | .m .pass _ =>
    if s.pos.step == .attackers && !s.cc.c.ps.stepDone && !s.cc.attacksDeclared &&
        gate D s (.attack []) then .attack []
    else if s.pos.step == .blockers && !s.cc.c.ps.stepDone && !s.cc.blocksDeclared &&
        s.cc.blk.isEmpty && gate D s (.block []) then .block [] else i
  | _ => i

section run
variable (R : Rules) (D : DRules) (P : CPerm) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

def rstep (s : FC) (i : FIn) : FC :=
  if gate D s i && cgate P s i && passOK D s i then
    lstep (rulesAt R P s) ctr cpy dest tgt legal X a s (declareOnPass D s i)
  else s

def rrun (is : List FIn) (s : FC) : FC := is.foldl (rstep R D P ctr cpy dest tgt legal X a) s
end run

theorem rrun_ok (R : Rules) (hR : RulesOK R.table.n R) (D : DRules) (P : CPerm) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) : ∀ (is : List FIn) (s : FC),
    GameOK R.table.n s → GameOK R.table.n (rrun R D P ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => by
    simp only [rrun, List.foldl_cons]
    apply rrun_ok R hR D P X hX ctr cpy dest tgt legal a is
    unfold rstep; split
    · exact lrun_ok (rulesAt R P s) (rulesAt_ok R P s hR) X hX ctr cpy dest tgt legal a [declareOnPass D s i] s h
    · exact h

/-- THEOREM (headline with every gate): from a fresh game, any input sequence, any game-rule
effects on declarations and casting, the game is never in an invalid state -/
theorem rules_game_ok (R : Rules) (hR : RulesOK R.table.n R) (D : DRules) (P : CPerm) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (is : List FIn) : GameOK R.table.n (rrun R D P ctr cpy dest tgt legal X a is s) :=
  rrun_ok R hR D P X hX ctr cpy dest tgt legal a is s (fresh_ok _ s hs)

theorem refused_nothing (R D P ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (h : gate D s i = false ∨ cgate P s i = false ∨ passOK D s i = false) :
    rstep R D P ctr cpy dest tgt legal X a s i = s := by
  unfold rstep; rcases h with h | h | h <;> simp [h]

theorem repeat_attack_no_change (R D P ctr cpy dest tgt legal X a) (s : FC) (as : ADecl)
    (h : s.cc.attacksDeclared = true) :
    rstep R D P ctr cpy dest tgt legal X a s (.attack as) = s :=
  refused_nothing R D P ctr cpy dest tgt legal X a s (.attack as)
    (Or.inl (repeat_attack_refused D s as h))

theorem repeat_block_no_change (R D P ctr cpy dest tgt legal X a) (s : FC) (B : BDecl)
    (h : s.cc.blocksDeclared = true) :
    rstep R D P ctr cpy dest tgt legal X a s (.block B) = s :=
  refused_nothing R D P ctr cpy dest tgt legal X a s (.block B)
    (Or.inl (repeat_block_refused D s B h))

/-- THEOREM (508.1d + 508.1): with nothing declared, a pass in the declare attackers step is
refused while some declaration obeys more requirements than declaring nothing -/
theorem pass_needs_declaration (R D P ctr cpy dest tgt legal X a) (s : FC)
    (hst : s.pos.step = .attackers) (hfirst : s.cc.attacksDeclared = false)
    (hno : gate D s (.attack []) = false) (d : ADecl) (hd : d ∈ atkCands D s)
    (hg : gate D s (.attack d) = true) :
    rstep R D P ctr cpy dest tgt legal X a s (.m .pass) = s := by
  apply refused_nothing; right; right
  have hany : (atkCands D s).any (fun d => gate D s (.attack d)) = true :=
    List.any_eq_true.mpr ⟨d, hd, hg⟩
  simp [passOK, hst, hfirst, hno, hany]

theorem pass_declares_no_attackers (R D P ctr cpy dest tgt legal X a) (s : FC)
    (hst : s.pos.step = .attackers) (hready : s.cc.c.ps.stepDone = false)
    (hfirst : s.cc.attacksDeclared = false)
    (hg : gate D s (.attack []) = true) :
    rstep R D P ctr cpy dest tgt legal X a s (.m .pass) =
      rstep R D P ctr cpy dest tgt legal X a s (.attack []) := by
  simp [rstep, declareOnPass, passOK, gate, cgate, hst, hready, hfirst] at hg ⊢
  simp [hg]

theorem pass_declares_no_blockers (R D P ctr cpy dest tgt legal X a) (s : FC)
    (hst : s.pos.step = .blockers) (hready : s.cc.c.ps.stepDone = false)
    (hfirst : s.cc.blocksDeclared = false) (he : s.cc.blk = [])
    (hg : gate D s (.block []) = true) :
    rstep R D P ctr cpy dest tgt legal X a s (.m .pass) =
      rstep R D P ctr cpy dest tgt legal X a s (.block []) := by
  simp [rstep, declareOnPass, passOK, gate, cgate, hst, hready, hfirst, he] at hg ⊢
  simp [hg]

theorem later_pass (D : DRules) (s : FC) (hst : s.pos.step = .blockers)
    (h : s.cc.blocksDeclared = true) :
    declareOnPass D s (.m .pass) = .m .pass := by
  simp [declareOnPass, hst, h]

theorem pass_needs_blockers (R D P ctr cpy dest tgt legal X a) (s : FC)
    (hst : s.pos.step = .blockers) (hfirst : s.cc.blocksDeclared = false) (he : s.cc.blk = [])
    (hno : gate D s (.block []) = false) (d : BDecl) (hd : d ∈ blkCands s)
    (hg : gate D s (.block d) = true) :
    rstep R D P ctr cpy dest tgt legal X a s (.m .pass) = s := by
  apply refused_nothing; right; right
  have hany : (blkCands s).any (fun d => gate D s (.block d)) = true :=
    List.any_eq_true.mpr ⟨d, hd, hg⟩
  simp [passOK, hst, hfirst, he, hno, hany]

/-- THEOREM (no deadlock): passing is refused only when some declaration would be accepted -/
theorem pass_or_declare (D : DRules) (s : FC) (h : passOK D s (.m .pass) = false) :
    (∃ d ∈ atkCands D s, gate D s (.attack d) = true) ∨ (∃ d ∈ blkCands s, gate D s (.block d) = true) := by
  simp only [passOK] at h
  split at h
  · left; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    exact List.any_eq_true.mp h.2
  · split at h
    · right; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      exact List.any_eq_true.mp h.2
    · cases h

theorem cgate_none (s : FC) (i : FIn) : cgate {} s i = true := by
  cases i with
  | m mv _ => cases mv <;> simp [cgate]
  | castC => simp [cgate]
  | _ => rfl

theorem gate_none (s : FC) (i : FIn) (hi : ∀ as, i ≠ .attack as) (hb : ∀ B, i ≠ .block B) :
    gate {} s i = true := by
  cases i with
  | attack as => exact absurd rfl (hi as)
  | block B => exact absurd rfl (hb B)
  | _ => rfl

/-- no casting effects: the declaration-gate loop, in the real phase -/
theorem rstep_decl (R D ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    rstep R D {} ctr cpy dest tgt legal X a s i =
      if gate D s i && passOK D s i then
        lstep (rulesAt R {} s) ctr cpy dest tgt legal X a s (declareOnPass D s i)
      else s := by
  simp [rstep, cgate_none]

/-- no declaration effects, input not a declaration: the casting-gate loop -/
theorem passOK_none (s : FC) (i : FIn) : passOK {} s i = true := by
  have ha (h : s.cc.attacksDeclared = false) : gate {} s (.attack []) = true := by
    simp only [gate, attackGate_eq, h, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    have noTargets (creatures : List Nat) : opts [] creatures = [[]] := by
      induction creatures with
      | nil => rfl
      | cons creature rest ih => simp [opts, ih]
    have candidates : atkCands {} s = [[]] := by
      simp only [atkCands, attackCandidateTargets, List.filter_nil, noTargets]
      split <;> simp [attackRangesOK]
    simp [candidates, Req.maxOK]
  have hb (h : s.cc.blocksDeclared = false) : gate {} s (.block []) = true := by
    simp only [gate, h, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨nil_blkCands s, by simp [Req.maxOK, Req.count]⟩
  cases i with
  | m mv _ =>
    cases mv <;> cases hA : s.cc.attacksDeclared <;> cases hB : s.cc.blocksDeclared <;>
      simp [passOK, ha, hb, hA, hB]
  | _ => rfl

theorem rstep_cast (R P ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hi : ∀ as, i ≠ .attack as) (hb : ∀ B, i ≠ .block B)
    (hp : declareOnPass {} s i = i) :
    rstep R {} P ctr cpy dest tgt legal X a s i = cstep R P ctr cpy dest tgt legal X a s i := by
  simp [rstep, cstep, gate_none s i hi hb, passOK_none, hp]

end CR.GameRules

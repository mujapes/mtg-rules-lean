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
* `rstep_decl` / `rstep_cast` : with an empty side, the loop is exactly the other gate's loop
                                (each gate's theorems carry over unchanged);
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
    if s.pos.step == .attackers && s.cc.atk.isEmpty then
      gate D s (.attack []) || !(atkCands D s).any (fun d => gate D s (.attack d))
    else if s.pos.step == .blockers && s.cc.blk.isEmpty then
      gate D s (.block []) || !(blkCands s).any (fun d => gate D s (.block d))
    else true
  | _ => true

section run
variable (R : Rules) (D : DRules) (P : CPerm) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

def rstep (s : FC) (i : FIn) : FC :=
  if gate D s i && cgate P s i && passOK D s i then lstep (rulesAt R P s) ctr cpy dest tgt legal X a s i else s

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
    · exact lrun_ok (rulesAt R P s) (rulesAt_ok R P s hR) X hX ctr cpy dest tgt legal a [i] s h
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

/-- THEOREM (508.1d + 508.1): with nothing declared, a pass in the declare attackers step is
refused while some declaration obeys more requirements than declaring nothing -/
theorem pass_needs_declaration (R D P ctr cpy dest tgt legal X a) (s : FC)
    (hst : s.pos.step = .attackers) (he : s.cc.atk = [])
    (hno : gate D s (.attack []) = false) (d : ADecl) (hd : d ∈ atkCands D s)
    (hg : gate D s (.attack d) = true) :
    rstep R D P ctr cpy dest tgt legal X a s (.m .pass) = s := by
  apply refused_nothing; right; right
  have hany : (atkCands D s).any (fun d => gate D s (.attack d)) = true :=
    List.any_eq_true.mpr ⟨d, hd, hg⟩
  simp [passOK, hst, he, hno, hany]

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
      if gate D s i && passOK D s i then lstep (rulesAt R {} s) ctr cpy dest tgt legal X a s i else s := by
  simp [rstep, cgate_none]

/-- no declaration effects, input not a declaration: the casting-gate loop -/
theorem passOK_none (s : FC) (i : FIn) : passOK {} s i = true := by
  have ha : gate {} s (.attack []) = true := by
    simp only [gate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨nil_opts _ _, by simp [Req.maxOK, Req.count]⟩
  have hb : gate {} s (.block []) = true := by
    simp only [gate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨nil_subsets _, by simp [Req.maxOK, Req.count]⟩
  cases i with
  | m mv _ => cases mv <;> simp [passOK, ha, hb]
  | _ => rfl

theorem rstep_cast (R P ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hi : ∀ as, i ≠ .attack as) (hb : ∀ B, i ≠ .block B) :
    rstep R {} P ctr cpy dest tgt legal X a s i = cstep R P ctr cpy dest tgt legal X a s i := by
  simp [rstep, cstep, gate_none s i hi hb, passOK_none]

end CR.GameRules

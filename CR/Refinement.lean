import CR.ConsistGame
import CR.PTRefine
import CR.PTDepend
import CR.Termination
/-!
# Refinement (PLAN goal 2): perfected rewords implemented by the real loop agree with the
literal existing rules wherever the existing rule is defined

Numbers = HOLES.md / REWORDS.md.

| reword | loop implementation | refinement theorem here | status |
|---|---|---|---|
| 57 (506.4c/509.1a) | `blkDef` (current target, else declared defender 508.5) | `r57_blocker` | proven |
| 2 (613.6 lock vs 613.8) | `PTLock.ptK` (effects locked at first sublayer) | `r2_lock` (single-layer abilities: = unlocked `ptL`) | proven |
| 1 (613.8b loops) | `PTDepend.ptD` (dependency order, loop group) | `r1_general` (no dependency possible, i.e. P/T-blind abilities: = `ptK`); `r1_depend_static_free`; regression `R1Witness.r1_fixed` (GAPS 261 fixed) | proven |
| 78 (613.7a ties) | `CEff.pos` = text position (static ability index on the object), `before` breaks ts ties by it; set in `staticEffs` / `PTLock.lockedEffs` | `r78_refines` (no genuine ties: = literal timestamp order), `r78_ties` (ties: earlier text first) | proven |
| 231 (704.3 terminates) | `wsys` window, measure μ | `r231_window` (= literal "repeat until none applies", fuel-free; ends settled) | proven |
| 58 (502.2 day/night) | `FC.dn`, `FC.casts`, `dnTurn` at each new turn | `r58_refines` (= literal 502.2 on the turn history), `r58_first`, `r58_left`, `r58_input_keeps`, `r58_step_keeps` | proven |
| 86 (616.1 chooser) | `RCtx.pick` gets the chooser; `damageStepR` uses `chooser` | `r86_refines` (= literal affected player), `r86_fallback`, `r86_loop` | proven |
-/
namespace CR.Refinement
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.DeclGate

/-- REFINEMENT 57: wherever literal 509.1a is defined (the attacker still attacks a player,
planeswalker or battle), the loop's blocking player is exactly 509.1a's -/
theorem r57_blocker (s : FC) (a d : Nat)
    (h : defOf s.cc.c.ps.s.g s.cc.prot (s.cc.dfd a) = some d) : blkDef s.cc a = some d :=
  CR.ConsistGame.present_is_509 s a d h

/-- REFINEMENT 2: for abilities whose effects lie in one layer (where literal 613.6/613.8 never
conflict), the locked rule the loop uses equals the literal per-sublayer rule -/
theorem r2_lock (base sab ds) (h : CR.PTRefine.SingleLayer sab) (hw : CR.PTRefine.PTBlindW sab) :
    CR.PTLock.ptK base sab ds = CR.PTLayered.ptL base sab ds :=
  CR.PTRefine.ptK_eq_ptL base sab ds h hw

/-- REFINEMENT 1 (partial): with no static abilities (no dependency can exist) the
dependency-ordered rule equals the timestamp-ordered locked rule -/
theorem r1_depend_static_free (base ds) :
    CR.PTDepend.ptD base (fun _ => []) ds = CR.PTLock.ptK base (fun _ => []) ds :=
  CR.PTDepend.ptD_nil base ds

/-- REFINEMENT 231: the loop's SBA phase is literal 704.3 ("perform all, repeat until none
applies"): any bound ≥ μ gives the same result, and it ends with no SBA applicable and no
triggered ability waiting -/
theorem r231_window (abil : GO → List GPat) (k n active : Nat) (s : WG) (hk : μ s.g ≤ k) :
    windowF (wsys abil) k n active s = window (wsys abil) n active s ∧
    applies (window (wsys abil) n active s).g = false ∧ (window (wsys abil) n active s).pend = [] :=
  ⟨windowF_eq abil k n active s hk, game_window_ready abil n active s⟩



/-- REFINEMENT 78: wherever literal 613.7 decides (no genuine timestamp tie inside a layer), the
loop's tie-aware order is the literal timestamp order; the characteristics are the same -/
theorem r78_refines {χ : Type} (base : χ) (es : List (CEff χ))
    (h : ∀ a ∈ es, ∀ b ∈ es, a.layer.rank = b.layer.rank → a.ts = b.ts → a.ap = b.ap ∧ a.pos = b.pos) :
    chars base es = (es.mergeSort beforeTs).foldl (fun c e => e.f c) base :=
  chars_refines78 base es h

/-- 613.7a ties (reword 78): same layer and timestamp, the effect from earlier text applies first -/
theorem r78_ties {χ : Type} (es : List (CEff χ)) (a b : CEff χ) (hab : [b, a].Sublist (order es))
    (hl : a.layer.rank = b.layer.rank) (ht : a.ts = b.ts) (ha : a.ap = b.ap) (hp : a.pos < b.pos) : False :=
  tie_text_order es a b hab hl ht ha hp

/-- REFINEMENT 1 (general): when no effect can depend on another (P/T-blind static abilities:
inside layer 7 only P/T change), the dependency rule (613.8) is exactly literal 613.7
timestamp order with 613.6 locking -/
theorem r1_general (base sab ds) (h : CR.PTStatic.PTBlind sab) :
    CR.PTDepend.ptD base sab ds = CR.PTLock.ptK base sab ds :=
  CR.PTDepend.ptD_eq_ptK base sab ds h

/-! ## GAPS 261 regression: a resolved effect and a static ability in one sublayer follow
timestamp order (613.7). A static "base P/T 3/3" (7b, timestamp 1) and a resolved "becomes
0/1" (7b, timestamp 5): the later effect wins, 0/1. (Before the fix ptD gave 3/3.) -/
namespace R1Witness
open CR.PTStatic CR.PTLayered CR.PTLock CR.PTDepend
def abS : Sab := fun _ src => [(src.p.id, .ptSet, fun _ => (3, 3))]
def sab : Nat → List Sab := fun n => if n == 7 then [abS] else []
def base : Nat → Int × Int := fun _ => (2, 2)
def bear : GO :=
  { zone := .battlefield, p := { id := 0, ctrl := 0, tough := 2, damage := 0, dt := false,
                                  legend := false, name := 7, power := 2, ts := 1 } }
def g0 : Game := { objs := [bear], pls := [] }
def ds : List DEff := [{ obj := 0, eff := { layer := .ptSet, ts := 5, f := fun _ => (0, 1) }, dur := .eot }]

theorem r1_fixed : ptD base sab ds g0 bear = (0, 1) ∧ ptK base sab ds g0 bear = (0, 1) := by
  native_decide
end R1Witness

/-! ## Reword 86 (616.1): who chooses among replacement effects in the loop -/

/-- literal 616.1: the affected player (damaged player, or controller of the damaged
permanent); undefined (none) when no affected object or player exists -/
def lit616 (g : Game) (a : Nat × Tgt × Nat) : Option Nat :=
  match a.2.1 with
  | .pl p => some p
  | .obj t => (permOf g t).map (·.ctrl)

/-- REFINEMENT 86: wherever literal 616.1 names the chooser, the loop's chooser is that player -/
theorem r86_refines (g : Game) (a : Nat × Tgt × Nat) (p : Nat) (h : lit616 g a = some p) :
    chooser g a = p := by
  obtain ⟨d, t, n⟩ := a
  cases t with
  | pl q => simpa [lit616, chooser] using h
  | obj i =>
    simp only [lit616, chooser] at h ⊢
    cases hp : permOf g i with
    | none => simp [hp] at h
    | some o => simp [hp] at h; simpa using h

/-- reword 86 where 616.1 is silent (the damaged object is gone): the controller of the source -/
theorem r86_fallback (g : Game) (d i n c : Nat) (h : permOf g i = none)
    (hd : (permOf g d).map (·.ctrl) = some c) : chooser g (d, .obj i, n) = c := by
  simp [chooser, h, hd]

/-- the loop's combat damage asks exactly that chooser for each event (614/616 through `X.pick`) -/
theorem r86_loop (X : RCtx) (g : Game) (ds asg) :
    damageStepR X g ds asg =
      (shMerge g (asg.filter (dealsNow g ds)) []).foldl
        (fun h a => primRD (srcOf g a.1) (X.pick (chooser g a)) (X.reps g (srcOf g a.1)) a.1 h (toPrim a)) g := rfl

/-! ## Reword 58 (502.2): day/night as each new turn begins -/

/-- REFINEMENT 58: whenever literal 502.2 is defined (there is a previous turn, the loop's
turn that just ended, and its active player is still in the game), the loop's day/night
after entering the new turn is literal 502.2 applied to the full turn history -/
theorem r58_refines (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (hist : List CR.DayNightPrev.Turn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hu : (advStepX R (skipX R s X) a (fsOf s)).pos.step = .untap)
    (hin : (s.cc.c.ps.s.g.pls[s.pos.active]?).any (fun x => !x.lost) = true)
    (hl : hist.getLast? = some ⟨s.pos.active, s.casts⟩) :
    (fcstep R ctr cpy dest tgt legal X a s i).dn = s.dn.map (fun d => CR.DayNightPrev.check d hist) := by
  simp only [fcstep, hd, hh, ite_true, Bool.false_eq_true, ite_false]
  rw [if_pos hu]
  unfold dnTurn; rw [if_pos hin]
  congr 1; funext d
  cases d <;> simp [CR.DayNightPrev.check, hl]

/-- reword 58, first half: no previous turn, no change (literal 502.2 undefined) -/
theorem r58_first (d : CR.DayNightPrev.DN) : CR.DayNightPrev.check d [] = d :=
  CR.DayNightPrev.first_turn_skip d

/-- reword 58, second half: the previous turn's active player has left, the check is skipped -/
theorem r58_left (g : Game) (pl n dn) (h : (g.pls[pl]?).any (fun x => !x.lost) = false) :
    dnTurn g pl n dn = dn := by
  simp [dnTurn, h]

/-- within a turn day/night never changes: a player input (not a step change) keeps it -/
theorem r58_input_keeps (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : s.cc.c.ps.stepDone = false) :
    (fcstep R ctr cpy dest tgt legal X a s i).dn = s.dn := by
  unfold fcstep; simp only [h, Bool.false_eq_true, ite_false]
  split <;> (try split) <;> (try split) <;> first | rfl | (unfold preAct; split <;> rfl)

/-- a step change that does not begin a new turn keeps it -/
theorem r58_step_keeps (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (hd : s.cc.c.ps.stepDone = true)
    (hh : holdC R s = false) (hu : (advStepX R (skipX R s X) a (fsOf s)).pos.step ≠ .untap) :
    (fcstep R ctr cpy dest tgt legal X a s i).dn = s.dn := by
  simp only [fcstep, hd, hh, ite_true, Bool.false_eq_true, ite_false]
  rw [if_neg hu]

end CR.Refinement

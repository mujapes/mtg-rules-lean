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
theorem r2_lock (base sab ds) (h : CR.PTRefine.SingleLayer sab) :
    CR.PTLock.ptK base sab ds = CR.PTLayered.ptL base sab ds :=
  CR.PTRefine.ptK_eq_ptL base sab ds h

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
    (h : ∀ a ∈ es, ∀ b ∈ es, a.layer.rank = b.layer.rank → a.ts = b.ts → a.pos = b.pos) :
    chars base es = (es.mergeSort beforeTs).foldl (fun c e => e.f c) base :=
  chars_refines78 base es h

/-- 613.7a ties (reword 78): same layer and timestamp, the effect from earlier text applies first -/
theorem r78_ties {χ : Type} (es : List (CEff χ)) (a b : CEff χ) (hab : [b, a].Sublist (order es))
    (hl : a.layer.rank = b.layer.rank) (ht : a.ts = b.ts) (hp : a.pos < b.pos) : False :=
  tie_text_order es a b hab hl ht hp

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
end CR.Refinement

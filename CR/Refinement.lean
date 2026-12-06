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
| 1 (613.8b loops) | `PTDepend.ptD` (dependency order, loop group) | `r1_depend_static_free` (no static abilities: = `ptK`) | partial |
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

end CR.Refinement

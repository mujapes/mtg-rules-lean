import CR.GameStrike
/-!
# R112: 702.4d / 702.7c on the machine's two combat damage steps (a LEAF)

`Gm.stepDealers x` is who deals damage in the current step of the loop's strike flow (`Gm.dealXG`):
in the second step (`x.stage ≠ 0`) it reads the step-1 snapshot (`kwSnap`) and the keywords now (`kwNow`).
-/
namespace CR.StrikeM
open CR CR.Gm

theorem second (x : FX) (hs : x.stage ≠ 0) :
    stepDealers x = (strikeSteps (dealers x.fd.fb) (kwSnap x) (kwNow (gOf x)) (alive (gOf x))).getD 1 [] := by
  simp [stepDealers, hs]

/-- THEOREM (702.4d): in the second combat damage step, a creature still in combat that has double
strike now deals damage, whatever it had before -/
theorem double_strike_hits (x : FX) (hs : x.stage ≠ 0) (c : Nat) (hc : c ∈ dealers x.fd.fb)
    (hal : alive (gOf x) c = true) (hd : (kwNow (gOf x) c).ds = true)
    (hany : (dealers x.fd.fb).any (fun c => (kwSnap x c).fs || (kwSnap x c).ds) = true) :
    c ∈ stepDealers x := by
  rw [second x hs]; unfold strikeSteps; rw [if_pos hany]
  simp [List.mem_filter, hc, hal, hd]

/-- THEOREM (702.7c): a creature that dealt damage in the first step (first or double strike at its
start) and does not have double strike now deals no damage in the second step -/
theorem no_double_hit (x : FX) (hs : x.stage ≠ 0) (c : Nat)
    (h1 : ((kwSnap x c).fs || (kwSnap x c).ds) = true) (hd : (kwNow (gOf x) c).ds = false) :
    c ∉ stepDealers x := by
  rw [second x hs]; unfold strikeSteps
  split
  · intro hm
    simp [List.mem_filter, hd] at hm
    simp_all
  · simp
end CR.StrikeM

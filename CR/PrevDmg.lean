import CR.DmgResult
import CR.Shields
/-!
# 615 + 120.3: prevention happens BEFORE damage results
Prevented damage was never dealt, so none of its 120.3 results happen — including lifelink
(120.3f) and deathtouch (702.2b) — and 120.8: fully prevented = no results at all.
-/
namespace CR.PrevDmg
open CR CR.Gm CR.Prev

def resultsAfter (u : Bool) (shs : List Sh) (src : SB.Perm) (ctl tox : Nat) (combat : Bool)
    (kind : Nat → Kind) (t : Tgt) (n : Nat) : List Res × List Sh :=
  let r := CR.Shields.run u n shs
  (results src ctl tox combat kind t r.1, r.2.2)

/-- every damage fully prevented: no results (no life loss, no lifelink, no deathtouch) -/
theorem all_prevented (u shs src ctl tox combat kind t n)
    (h : (CR.Shields.run u n shs).1 = 0) :
    (resultsAfter u shs src ctl tox combat kind t n).1 = [] := by
  simp [resultsAfter, h, results]

/-- no shields: same results as plain 120.3 -/
theorem no_shields (u src ctl tox combat kind t n) :
    (resultsAfter u [] src ctl tox combat kind t n).1 = results src ctl tox combat kind t n := by
  simp [resultsAfter, CR.Shields.run]

/-- unpreventable damage: full results, shields untouched (615.12) -/
theorem unprev_results (shs src ctl tox combat kind t n) :
    resultsAfter true shs src ctl tox combat kind t n = (results src ctl tox combat kind t n, shs) := by
  simp [resultsAfter, CR.Shields.unprev]
end CR.PrevDmg

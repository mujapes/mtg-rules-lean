/-!
# 701.60 suspect: a designation (not an ability, not copiable) granting menace + can't block
* 60a lasts until it leaves the battlefield or is unsuspected; 60d can't become suspected again
* 60b copies (707.2) don't copy it
* 60c menace and "can't block" while suspected: layer 6 grants recomputed from the flag, so
  "loses all abilities" (613.1f, later timestamp) removes menace/can't-block but NOT the flag
-/
namespace CR.Susp

structure P where
  suspected : Bool := false
  printedMenace : Bool := false
  losesAll : Bool := false   -- a later "loses all abilities" effect

def suspect (p : P) : P := { p with suspected := true }
def unsuspect (p : P) : P := { p with suspected := false }
def leave (_ : P) : P := {}

/-- layer 6 result: printed abilities, then suspected grants, then loses-all by timestamp
(the designation's grant is applied as the designation exists; a later loses-all removes it) -/
def menace (p : P) : Bool := !p.losesAll && (p.printedMenace || p.suspected)
def cantBlock (p : P) : Bool := !p.losesAll && p.suspected

theorem suspect_idem (p : P) : suspect (suspect p) = suspect p := rfl
theorem suspected_menace (p : P) (h : p.losesAll = false) : menace (suspect p) = true ∧ cantBlock (suspect p) = true := by
  simp [menace, cantBlock, suspect, h]
theorem leave_clears (p : P) : (leave p).suspected = false := rfl
/-- 701.60b: copiable values don't include it, so a copy starts unsuspected -/
def copyOf (p : P) : P := { printedMenace := p.printedMenace }
theorem copy_not_suspected (p : P) : (copyOf p).suspected = false := rfl
theorem loses_all_keeps_flag (p : P) : (suspect { p with losesAll := true }).suspected = true ∧
    cantBlock (suspect { p with losesAll := true }) = false := by simp [suspect, cantBlock]
end CR.Susp

/-!
# power-comparison attack triggers
* 702.134 mentor: whenever this attacks, put a +1/+1 counter on target attacking creature with
  LESSER power (target legality rechecked on resolution, 608.2b)
* 702.149 training: whenever this attacks with another creature with GREATER power, put a
  +1/+1 counter on this
-/
namespace CR.Men

def mentorTgtOK (myPow tgtPow : Int) (tgtAttacking : Bool) : Bool := tgtAttacking && decide (tgtPow < myPow)

/-- training triggers iff some other attacker has greater power -/
def trains (me : Nat) (pow : Nat → Int) (attackers : List Nat) : Bool := attackers.any fun a => a != me && decide (pow me < pow a)

theorem mentor_not_equal (p : Int) (b : Bool) : mentorTgtOK p p b = false := by simp [mentorTgtOK]
/-- 608.2b: if the target grew to at least the mentor's power by resolution, no counter -/
theorem mentor_fizzles (m t : Int) (h : m ≤ t) (b : Bool) : mentorTgtOK m t b = false := by simp [mentorTgtOK]; omega

theorem alone_no_training (me : Nat) (pow : Nat → Int) : trains me pow [me] = false := by simp [trains]
theorem biggest_no_training (me : Nat) (pow : Nat → Int) (as : List Nat) (h : ∀ a ∈ as, pow a ≤ pow me) :
    trains me pow as = false := by
  simp [trains]; intro a ha _; have := h a ha; omega
end CR.Men

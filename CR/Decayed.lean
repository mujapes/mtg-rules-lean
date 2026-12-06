/-!
# 702.147 decayed: "This creature can't block" and "When this creature attacks, sacrifice it at end
of combat" (a delayed trigger, 603.7; fires once)
-/
namespace CR.Dec

def canBlock (decayed : Bool) : Bool := !decayed
/-- after combat: on the battlefield only if it didn't attack (or isn't decayed) -/
def afterCombat (decayed attacked : Bool) : Bool := !(decayed && attacked)

theorem never_blocks : canBlock true = false := rfl
theorem attacked_gone : afterCombat true true = false := rfl
theorem stayed_home (d : Bool) : afterCombat d false = true := by cases d <;> rfl
end CR.Dec

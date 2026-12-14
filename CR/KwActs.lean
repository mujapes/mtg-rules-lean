import CR.ExtStore
/-!
# Keyword actions as events: "whenever a creature [evolves / exploits / mentors / trains / ...]"
# (R33 breadth, one general rule on Event.ext)

Many keyword rules define a verb or a status that other abilities refer to: 702.100b evolves,
702.110b exploits, 702.122e becomes crewed, 702.128b embalmed, 702.134c mentors, 702.138b escaped,
702.140d mutates, 702.142b boasts, 702.143c foretells, 702.149c trains, 702.154c enlists,
702.170e plots, 702.185c warped, 702.189b firebends, 702.72c championed, 702.95b paired,
702.99b encoded. On the loop each is ONE extension event `Event.ext 9 [code, actor, other]`
emitted by the keyword's own resolution (or special action), and "whenever ... X" is the trigger
pattern `trigOn code`. So: the verb happens exactly when the keyword ability did it, an ability that
triggers on it sees it once per action, and no other keyword's action triggers it.
-/
namespace CR.KwActs
open CR CR.Gm CR.GameValid CR.Ext

def actTag : Nat := 9

/-- the keyword's action happened: code (which verb), actor, other object (-1 if none) -/
def did (g : Game) (code actor other : Int) : Game := emit g actTag [code, actor, other]

/-- "whenever [something] [verb]s": the event matches -/
def trigOn (code : Int) : Event → Bool
  | .ext t args => t == actTag && args.head? == some code
  | _ => false

/-- "whenever THIS [verb]s": the actor is the given object -/
def trigBy (code actor : Int) : Event → Bool
  | .ext t args => t == actTag && args.head? == some code && args.getD 1 (-1) == actor
  | _ => false

/-- THEOREM: the action is logged exactly once -/
theorem did_evs (g : Game) (code actor other : Int) :
    (did g code actor other).evs = g.evs ++ [.ext actTag [code, actor, other]] := rfl

/-- THEOREM: an ability triggering on the verb sees the action -/
theorem trig_did (code actor other : Int) : trigOn code (.ext actTag [code, actor, other]) = true := by
  simp [trigOn]

theorem trigBy_did (code actor other : Int) : trigBy code actor (.ext actTag [code, actor, other]) = true := by
  simp [trigBy]

/-- THEOREM: another keyword's action never triggers it -/
theorem trig_other (code code' actor other : Int) (h : code' ≠ code) :
    trigOn code (.ext actTag [code', actor, other]) = false := by
  simp [trigOn, h]

/-- THEOREM: "whenever this ..." does not trigger on another object's action -/
theorem trigBy_other (code actor actor' other : Int) (h : actor' ≠ actor) :
    trigBy code actor (.ext actTag [code, actor', other]) = false := by
  simp [trigBy, h]

/-- THEOREM: logging the action is bookkeeping only (every loop invariant holds, EffI.gen) -/
theorem did_book (code actor other : Int) : BookOnly (fun g => did g code actor other) :=
  fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def didE (code actor other : Int) : EffI :=
  .gen (fun _ o => o) (fun g => did g code actor other) (fun _ => kept_id) (did_book code actor other)

end CR.KwActs

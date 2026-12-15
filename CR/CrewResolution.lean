import CR.GameValidStackP6

/-! # 702.122e: the crew completion event names the creatures used -/

namespace CR.CrewResolution
open CR.Gm CR.GameValidStack

def membersFor (vehicle : Nat) : Event → Option (List Nat)
  | .ext tag (source :: _ :: members) =>
    if tag == crewResolutionEventTag && source == (vehicle : Int) then
      some (members.map Int.toNat)
    else none
  | _ => none

theorem crew_event_members (entry : Nat × Nat) (members : List Nat) :
    membersFor entry.1 (crewResolutionEvent entry members) = some members := by
  simp [membersFor, crewResolutionEvent, List.map_map, Function.comp_def]

theorem no_crew_record_has_no_event (s : WG) (entry : Nat × Nat)
    (missing : recordedCrewMembers s entry = none) :
    crewResolutionEvents entry s = [] := by
  simp [crewResolutionEvents, missing]

theorem crew_resolution_reports_tappers (s : WG) (entry : Nat × Nat) (members : List Nat)
    (paid : recordedCrewMembers s entry = some members) :
    (logResolution entry s).g.evs = s.g.evs ++ [crewResolutionEvent entry members, resolutionEvent entry] := by
  simp [logResolution, crewResolutionEvents, paid, List.append_assoc]

end CR.CrewResolution

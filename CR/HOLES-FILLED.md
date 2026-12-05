# Holes: rules gaps filled with chosen behaviour, and open items (for user review)

## Open (not yet modelled)
- 613.8 dependency: DONE in Depend.lean, loops per 613.8b (loop members by timestamp, before effects waiting on the loop). Waiting-on-loop effects ordering: own judgement.
- 603.3b controller chooses order of own simultaneous triggers: modelled as given order.
- 616.1 chooser: affected player's pick is a parameter (`pick`), any choice allowed.

## Filled
- Zones.lean: on a zone change the new object's controller resets to its owner (110.2 default). Source: CR 110.2 + 400.7 (not a hole strictly).
- Events.lean: 0 life change and redundant tap/untap are not events. Source: CR 119.9/119.10 (0 life gain = no event), 120.8 (0 damage); 0 life LOSS not stated in CR, extended by analogy (own judgement, no ruling found locally).
- 514.3a endless cleanup: CR 104.4b (mandatory loop = draw) + MTR 4.4 (lowest iteration count wins, all decline = draw) in Loops.lean. Tie on lowest number: earliest in turn order (own judgement, MTR silent).
- 704.5j legend rule: player chooses which to keep; modelled as keeping lowest id (choice not yet threaded). CR-defined choice, not a true hole.
- Game.lean: an object moved to the graveyard by an SBA keeps its id (400.7 new identity lives in Zones.move; to be joined).

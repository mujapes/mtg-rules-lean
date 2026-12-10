import CR.FcastRunP1
import CR.FcastRunP2
import CR.FcastRunP3
import CR.FcastRunP4
/-!
# 608.2g over whole games: once the free-cast window has closed, permissions come only from effects

Game.fcast holds the free-cast permissions (608.2g). The input that closes the window empties it
(dropC, FreeCast.window_closed). Over any whole game (lrun: any inputs, cards, choices, players
leaving) the relation `FR P s s'` holds: every permission in s' was already in s or satisfies P,
where P is any property that every permission an EFFECT grants has (`NG P`: the effect's
bookkeeping parts only add P-permissions; every other instruction leaves Game.fcast alone).
Nothing else in the loop (state-based actions, triggers, combat, turn steps, casting, mana,
players leaving) ever adds one: casting only removes the used one, the window closing clears all.
* `lrun_fr` the relation over whole games;
* `closed_stays_closed`: if no effect grants (P = False), a closed window stays closed for the
  rest of the game: fcast = [] in every later state;
* `after_close`: after a closing input, every permission later present was granted by an effect;
* cascade (702.85a) and discover (701.57a) grant exactly their own kinds of permission.
Same layout as OutsideRun (GAPS 284) / DelsRun (GAPS 303).
-/
-- CR.FcastRun is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

import CR.OutsideRunP1
import CR.OutsideRunP2
import CR.OutsideRunP3
/-!
# GAPS 284: over whole games the outside-the-game zone only shrinks (400.11c)

OR s s' : the cards outside the game in s' are a sublist of those in s (none added, none
changed, order kept). Every step of the loop keeps OR: effects by OutsideGame.run_outside_sub
(only EffI.fromOut takes a card out), every other step leaves Game.outside alone. Same layout
as DelsRun (GAPS 303). Main theorem `lrun_or` and `outside_never_grows`.
-/
-- CR.OutsideRun is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

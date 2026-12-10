import CR.DelsRunP1
import CR.DelsRunP2
import CR.DelsRunP3
/-!
# GAPS 303: a delayed trigger, once gone, never comes back (whole games)

Delayed triggers live in the window state (WG.dels), each with a uid from the counter WG.dfresh
when it joins (trigC, 603.7a). Only trigC and begT change WG.dels (removing expired or fired
ones, adding new ones with fresh uids); every other step of the loop copies the window state.
So over any whole game (lrun: any inputs, cards, choices) the relation DR holds between the
start and the end: the counter never goes down and every delayed trigger at the end either was
there at the start or is new (uid at least the start counter). Hence a delayed trigger that has
left WG.dels never returns, and (DelayExpire) only triggers in WG.dels can fire.
-/
-- CR.DelsRun is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

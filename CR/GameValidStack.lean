import CR.GameValidStackP1
import CR.GameValidStackP2
import CR.GameValidStackP3
import CR.GameValidStackP4
import CR.GameValidStackP5
import CR.GameValidStackP6
import CR.GameValidStackP7
import CR.GameValidStackP8
/-!
# Invariant 4: every SPELL entry on the stack (kind 0, see GAP 244 numbering) names an object
that is on the stack zone; abilities (odd = activated, even>0 = triggered) need no object.
-/
-- CR.GameValidStack is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

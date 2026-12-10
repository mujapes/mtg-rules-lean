import CR.GameValidP1
import CR.GameValidP2
import CR.GameValidP3
/-!
# Toward "no invalid game state": invariant 1 — ids are bounded by the fresh counter
Valid₁ g := every object's id < g.fresh. Then a fresh id (400.7) can never collide with a live
object. Proven preserved by the all-zones SBA step.
-/
-- CR.GameValid is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

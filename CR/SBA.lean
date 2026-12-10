import CR.SBAP1
import CR.SBAP2
import CR.SBAP3
/-!
# CR 704.5 — the state-based actions themselves, as an `SBASys` (Window.lean)

* 704.5a life ≤ 0 loses   * 704.5b drew from empty library loses   * 704.5c 10+ poison loses
* 704.5f toughness ≤ 0 dies   * 704.5g lethal damage dies   * 704.5h deathtouch damage dies
* 704.5i planeswalker with loyalty 0   * 704.5m Aura attached to nothing, to something gone,
         or to something illegal goes to the graveyard
* 704.5r counters over an ability's limit N: all but N removed (cap_settled)
* 704.5q plus-one and minus-one counters annihilate (measure counts counters too)
* 704.5n/p Equipment on illegal permanent, creature/battle attached: unattach (stays)
* 704.5k world rule: all worlds except the newest go; a tie for newest = all tied go
* 704.5s Saga at or past its final chapter, no chapter ability pending: sacrificed
* 704.5j legend rule: same name + same controller -> all but one go to the graveyard
* 704.3  all applicable SBAs happen simultaneously, then check again
Legend rule choice (704.5j "that player chooses"): G.keep ranks the legends; the lowest
(keep, id) stays. Any choice is a ranking (choose k: keep k = 0, others 1); default = lowest id.
Instance proves termination (measure: permanents + players still in the game), so
Window.sbaFix applies to the real 704 list.
-/
-- CR.SBA is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

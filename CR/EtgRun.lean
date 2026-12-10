import CR.EtgRunP1
import CR.EtgRunP2
import CR.EtgRunP3
/-!
# 601.2c/602.2b/603.3d whole games: every entry record's targets were legal when chosen

`WG.etg` holds one record (entry id, stack key, targets) per ability entry. Records are made in
exactly two places: an activation input (`preAct`, only when every chosen target passes `legalG`
in the state before the input) and the 603.3d announcement (`annW`, only kept triggers whose
chosen targets pass `legalG` in the state it announces in). Every other step copies, syncs
(`syncE`) or erases (`eraseU`) records. `ER L s t`: every record of t is one of s's or was born
legal (by `legalG L`, source = the record's object) in some state w no older than s (entry-id
counter `efresh` between s's and the record's own id, which is the counter at its birth).
* `lrun_er`: over ANY whole game (lrun: any inputs, cards, choices) ER holds start -> end
* `lrun_all_targets_ok`: from a game with no records, every record ever present was legal when made
-/
-- CR.EtgRun is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

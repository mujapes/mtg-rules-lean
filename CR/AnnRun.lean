import CR.AnnRunP1
import CR.AnnRunP2
import CR.AnnRunP3
/-!
# 603.3d whole games: the trigger log only grows, each trigger announces exactly once

WG.plog logs every triggered ability put on the stack (the 117.5 window appends what it puts);
WG.ann counts how many of them have announced their targets (annW sets it to the log length).
Every step of the loop either copies these fields, appends to the log (window) or moves the
count up to the log length (annW). So over any whole game (lrun: any inputs, cards, choices):
* `lrun_ar`: the log at the start is a prefix of the log at the end, and (while ann ≤ log length,
  true from a fresh game) the count only goes up and never passes the log length
* `announced_stays`: an entry once announced stays at the same place in the log and stays
  announced for the rest of the game; announcement batches (`annEvs` = log after ann) are disjoint
* `lrun_all_announced` (AnnounceLoop): with announce chains that end, after every input with
  priority to give, the whole log has announced: so every trigger announces exactly once
-/
-- CR.AnnRun is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

import CR.CtlRunP1
import CR.CtlRunP2
import CR.CtlRunP3
import CR.CtlRunP4
/-!
# GAPS 135 whole-run: lasting control effects (613.1b layer 2) survive every step of the loop

OR s s' (here: lasting control records persist): every control effect of s that is not "until
end of turn" is still in s'.g.ctleffs. Effects only append (EffI.control) and book effects keep
the list (BookOnly); cleanup (514.2) removes only eot ones. Same layout as OutsideRun.
Main: `lrun_ctl`, `assim_stays`.
-/
-- CR.CtlRun is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.

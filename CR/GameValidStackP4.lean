import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
import CR.GameValidStackP1
import CR.GameValidStackP2
import CR.GameValidStackP3
import CR.Phasing
import CR.StickerClock
-- part 4 of CR.GameValidStack (lines 992-1324 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid

def stormFlag : Nat := 207
def gravestormFlag : Nat := 216
def replicateFlag : Nat := 250
def demonstrateFlag : Nat := 255
def demonstrateChoiceTag : Nat := 151

/-!
# GAP 54 (404.1): countered objects go to owner's graveyard — abilities have no graveyard
General rule: countered -> if it is a card or a copy-of-card spell, owner's graveyard (copies
then cease to exist by SBA); if it is an ability, it simply ceases to exist (no owner).
# GAP 55 (400.4b vs 309.2c): dungeons also can't leave the command zone -> added to the list.
# GAP 56: duplicate rule, n/a.
-/
namespace CR.CounteredDest

inductive Obj | card | spellCopy | ability
inductive Dest | graveyard | gone

def onCounter : Obj → Dest
  | .card | .spellCopy => .graveyard
  | .ability => .gone

theorem ability_gone : onCounter .ability = .gone := rfl

inductive CmdType | plane | phenomenon | scheme | vanguard | conspiracy | dungeon | other
  deriving DecidableEq

def cantLeaveCommand (t : CmdType) : Bool := t != .other

theorem dungeon_stays : cantLeaveCommand .dungeon = true := rfl

end CR.CounteredDest

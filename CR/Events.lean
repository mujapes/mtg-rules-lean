import CR.Zones
/-!
# Events — every game action reports what happened (603.2, 603.6, 614.1, 700.1)

* 603.2   triggers fire on *events*; 614.1 replacements watch for *events*
* 120.3   damage results: to a player -> life loss (120.3a), to a creature -> marked damage (120.3e)
* 119.3   life gain/loss;  121.1 draw = move top of library to hand
* 701.26  tap/untap;  122.1 counters

Central contract (proved in EventsLemmas.lean), over ALL states: an action changes the game **iff** it emits
an event, and the events determine the change (so triggers/replacements see everything,
and nothing is seen that did not happen).
-/

namespace CR

/-- 506.3/508.1b: the object or player an attacker attacks. -/
inductive ATgt where
  | pl (p : Nat) | pw (id : Nat) | battle (id : Nat)
deriving DecidableEq, Repr

inductive Event where
  | zone    (old new : Nat) (frm to : Zone)   -- 400.7 / 603.6a
  | dmgObj  (src tgt n : Nat)                 -- 120.3e
  | lifeChg (p : Nat) (d : Int)               -- 119.3 (d ≠ 0)
  | tap     (o : Nat) (on : Bool)             -- 701.26
  | ctr     (o : Nat) (d : Int)               -- 122.1 (d ≠ 0)
  | target  (sid tgt ctl ix : Nat)            -- 115.10: stack entry (sid, ix) (controlled by `ctl`) targets object `tgt`
  | targetPl (sid pl ctl ix : Nat)            -- 115.10: stack entry (sid, ix) (controlled by `ctl`) targets player `pl`
  | created (o : Nat)                         -- 111.1/701.7a: a token is created on the battlefield
  | cast    (sid name ctl : Nat)              -- 601.2i: spell `sid` (card `name`) cast by `ctl`
  | begin   (st ap : Nat)                     -- 603.2b: a step or phase begins (step code, active player)
  | attacks (o : Nat)                         -- 508.3a: o is declared as an attacker
  | creatureAttacksTarget (o ap : Nat) (target : ATgt) -- 508.3a/c: ap declares o attacking this target
  | playerAttacks (ap : Nat)                 -- 508.3d: ap declares one or more attackers
  | playerAttacksPlayer (ap defender : Nat)   -- 508.3e: ap declares attackers directly at defender
  | targetAttacked (target : ATgt)            -- 508.3b: one or more declared attackers attack this target
  | attacksAlone (o ap : Nat)                 -- 506.5: o is the only attacker declared by ap
  | blocks  (b a : Nat)                      -- 509.3b/d: b blocks a
  | blocksAny (b : Nat)                      -- 509.3a: b blocks for the first time
  | becomesBlocked (a : Nat)                 -- 509.3c: a becomes blocked for the first time
  | unblocked (a : Nat)                      -- 509.3g: a has no blocker at the declaration
  | dmgPl   (src pl n : Nat) (cmb : Bool)                -- 120.3a/510.2: source src deals n damage to player pl (the life change follows)
  | phasedOut (o : Nat)                     -- 702.26 / 603.10b (R24): permanent o phases out
  | unattached (o host : Nat)               -- 701.3 / 603.10c (R24): o stops being attached to host
  | ctlLost (o pl : Nat)                    -- 603.10d (R24): pl loses control of o
  | countered (sid : Nat)                   -- 701.6 / 603.10e (R24): stack entry sid is countered
  | lost (pl : Nat)                         -- 104.3 / 603.10f (R24): pl loses the game
  | planeswalkAway (pl : Nat)               -- 901.8 / 603.10g (R24): pl planeswalks away from a plane
  | roll (pl s r k : Nat)                   -- 706.2/701.52a (R31, GAPS 339): pl rolled an s-sided die, natural result r; k = kind (1 = a roll to visit)
  | gift (pl opp : Nat)                     -- 702.174c (R31, GAPS 337 (5)): pl gives a gift to opp
  | airbend (pl : Nat)                      -- 701.65b (R31): pl airbends one or more objects
  | ext (tag : Nat) (args : List Int)       -- EXTENSION EVENT (item 0, 12-09): events of new rule features, tag owned by the leaf module that emits/reads them (CR/ExtStore)
deriving DecidableEq, Repr

end CR

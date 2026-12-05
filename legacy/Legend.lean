import Core
/-! Legend rule (704.5j; planeswalkers are legendary since 2017, the old "planeswalker
uniqueness rule" by subtype is gone). XMage sba/PlaneswalkerRuleTest. Names in a side table
(Core's Obj has no name). Two or more legendary permanents with the same name controlled by
the same player: that player keeps one (choice; modelled: the earliest), the rest go to the
graveyard. -/
def legendRule (name : Nat → Nat) (g : Game) : Game :=
  { g with objs := g.objs.map fun o =>
      let earlier := g.objs.takeWhile (·.id != o.id)
      if o.zone == .battlefield && earlier.any (fun e => e.zone == .battlefield &&
          e.controller == o.controller && name e.id == name o.id)
      then { o with zone := .graveyard } else o }

def jace (id c : Nat) : Obj := { id := id, zone := .battlefield, controller := c }
-- names: 1, 2 = "Jace, Memory Adept"; 3 = "Jace Beleren"
def nm (id : Nat) : Nat := if id == 3 then 2 else 1

theorem planeswalker_rule :
    -- testDontDestroySamePlaneswalkers: same name, different controllers: both stay
    ((legendRule nm { objs := [jace 1 1, jace 2 2], life := 20 }).objs.map (·.zone) = [.battlefield, .battlefield]) ∧
    -- testDontDestroySameSubtype: different names (both Jace): both stay
    ((legendRule nm { objs := [jace 3 1, jace 2 2], life := 20 }).objs.map (·.zone) = [.battlefield, .battlefield]) ∧
    -- testDestroySamePlaneswalkers: same name, same controller: one goes
    ((legendRule nm { objs := [jace 1 1, jace 2 1], life := 20 }).objs.map (·.zone) = [.battlefield, .graveyard]) := by decide

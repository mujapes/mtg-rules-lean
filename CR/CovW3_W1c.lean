import CR.CovW1_K25
import CR.ActEv
/-!
# W3 warm-up: amass (701.47a, 701.47b) on the machine

701.47a "amass [subtype] N": if you don't control an Army creature, create a 0/0 black [subtype] Army
creature token; choose an Army creature you control; put N +1/+1 counters on it; if it isn't a
[subtype], it becomes one in addition to its other types (a layer-4 entry, Game.teffs). 701.47b: the
player "amassed" after the process, whatever was possible (ActEv event [14, player, N]).
-/
namespace CR.CovW3_W1c
open CR CR.Gm CR.GameValid CR.ActEv

def armySub : Nat := 9030

/-- an Army creature pl controls -/
def isArmy (pl : Nat) (o : GO) : Bool := o.zone == .battlefield && o.p.ctrl == pl && o.p.isCreature && o.p.subs.contains armySub

def armyP (pl ty : Nat) : SB.Perm :=
  { id := 0, ctrl := pl, tough := 0, damage := 0, dt := false, legend := false, name := 0, power := 0,
    creatureOrBattle := true, color := 2 ^ SB.Col.black, subs := [ty, armySub] }

/-- the Army chosen: the player's choice (Game.picks) if it is an Army they control, else their first one -/
def chosenArmy (g : Game) (pl key : Nat) : Nat :=
  if g.objs.any (fun o => o.p.id == g.picks (pl, key) && isArmy pl o) then g.picks (pl, key)
  else ((g.objs.find? (isArmy pl)).map (·.p.id)).getD 0

def hasSub (g : Game) (a ty : Nat) : Bool := g.objs.any fun o => o.p.id == a && o.p.subs.contains ty

/-- 701.47a/b -/
def amassE (pl ty n key : Nat) : EffI :=
  .seq (.look (fun g => if g.objs.any (isArmy pl) then 1 else 0) fun b =>
          if b = 1 then .prims 0 [] else .under (.token (armyP pl ty)) pl)
   (.seq (.look (fun g => chosenArmy g pl key) fun a =>
          .seq (.prims 0 [.plus a n])
               (.look (fun g => if hasSub g a ty then 1 else 0) fun h =>
                  if h = 1 then .prims 0 [] else .typeC a false 0 false [ty] false))
         (actEv 14 pl n))

/-- THEOREM (701.47a): with no Army creature, the first step creates the Army token (under pl's
control); with one, it does nothing -/
theorem amass_token (pl ty : Nat) (g : Game) :
    (EffI.look (fun g => if g.objs.any (isArmy pl) then 1 else 0) fun b =>
          if b = 1 then .prims 0 [] else .under (.token (armyP pl ty)) pl).run g =
      if g.objs.any (isArmy pl) then g else (EffI.under (.token (armyP pl ty)) pl).run g := by
  simp only [EffI.run]; split <;> simp_all [EffI.run, runPrims]

/-- THEOREM (701.47a): the chosen Army gets N +1/+1 counters, then, if it isn't of the subtype, a
layer-4 entry makes it that subtype in addition to its other types; otherwise nothing more -/
theorem amass_counters (pl ty n a : Nat) (g : Game) :
    (EffI.seq (.prims 0 [.plus a n]) (.look (fun g => if hasSub g a ty then 1 else 0) fun h =>
        if h = 1 then .prims 0 [] else .typeC a false 0 false [ty] false)).run g =
      if hasSub (runPrims 0 g [.plus a n]) a ty then runPrims 0 g [.plus a n]
      else (EffI.typeC a false 0 false [ty] false).run (runPrims 0 g [.plus a n]) := by
  simp only [EffI.run]; split <;> simp_all [EffI.run, runPrims]

/-- THEOREM (701.47b): the player "amassed" after the whole process: the amass event is the last
event, whatever of it was possible (N > 0) -/
theorem amass_event (pl ty n key : Nat) (g : Game) (hn : n ≠ 0) :
    ∃ g1 : Game, (amassE pl ty n key).run g = (actEv 14 pl n).run g1 ∧
      ((amassE pl ty n key).run g).evs = g1.evs ++ [.ext evTag [14, (pl : Int), (n : Int)]] := by
  refine ⟨_, rfl, actEv_last 14 pl n _ hn⟩

end CR.CovW3_W1c

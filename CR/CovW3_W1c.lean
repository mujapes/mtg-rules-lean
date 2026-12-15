import CR.CovW1_K25
import CR.ActEv
import CR.ReplGame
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

/-- An Army creature the player currently controls, using its live
subtypes and controller. -/
def isArmy (g : Game) (pl : Nat) (o : GO) : Bool :=
  let now := UNow.uNow g.tbase g o o.p.id
  onBf o && !(g.out.any (·.1 == o.p.id)) && now.ctrl == pl && now.ty.cre &&
    now.ty.subs.contains armySub

def armyP (pl ty : Nat) : SB.Perm :=
  { id := 0, ctrl := pl, tough := 0, damage := 0, dt := false, legend := false, name := 0, power := 0,
    creatureOrBattle := true, color := 2 ^ SB.Col.black, subs := [ty, armySub],
    ctype := 2 ^ SB.CT.creature, tyP := some (2 ^ SB.CT.creature, true, [ty, armySub]) }

/-- An absent Army has no reference. An actual Army with id zero can
still be selected. -/
def chosenArmy (g : Game) (pl key : Nat) : Option Nat :=
  let armies := (g.objs.filter (isArmy g pl)).map (·.p.id)
  let preferred := g.picks (pl, key)
  if armies.contains preferred then some preferred else armies.head?

def hasSub (g : Game) (a ty : Nat) : Bool :=
  (findBf g a).any fun o => (UNow.uNow g.tbase g o a).ty.subs.contains ty

private def prepareArmy (player ty : Nat) : EffI :=
  .look (fun g => if g.objs.any (isArmy g player) then 1 else 0) fun existsArmy =>
    if existsArmy = 1 then .prims 0 [] else .under (.token (armyP player ty)) player

private def amassChosen (ty n : Nat) (chosen : Option Nat) : EffI :=
  match chosen with
  | none => .prims 0 []
  | some a =>
    .seq (.prims 0 [.plus a n]) (.look (fun g => if hasSub g a ty then 1 else 0) fun already =>
      if already = 1 then .prims 0 [] else .typeC a false 0 false [ty] false)

private def amassDone (player n : Nat) : EffI :=
  .book (fun g => { g with evs := g.evs ++ [.ext evTag [14, (player : Int), (n : Int)]] })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- The reference is fixed before any counter replacement. A later part
of this same effect can use it even if no counters were added. -/
def amassWithRef (player ty n key : Nat) (onArmy : Option Nat → EffI) : EffI :=
  .seq (prepareArmy player ty) (ReplGame.lookL (fun g => (chosenArmy g player key).toList) fun cards =>
    let chosen := cards.head?
    .seq (amassChosen ty n chosen) (.seq (amassDone player n) (onArmy chosen)))

def amassE (player ty n key : Nat) : EffI :=
  amassWithRef player ty n key (fun _ => .prims 0 [])

/-- THEOREM (701.47a): with no Army creature, the first step creates the Army token (under pl's
control); with one, it does nothing -/
theorem amass_token (pl ty : Nat) (g : Game) :
    (prepareArmy pl ty).run g =
      if g.objs.any (isArmy g pl) then g else (EffI.under (.token (armyP pl ty)) pl).run g := by
  simp only [prepareArmy, EffI.run]; split <;> simp_all [EffI.run, runPrims]

/-- THEOREM (701.47a): the chosen Army gets N +1/+1 counters, then, if it isn't of the subtype, a
layer-4 entry makes it that subtype in addition to its other types; otherwise nothing more -/
theorem amass_counters (pl ty n a : Nat) (g : Game) :
    (EffI.seq (.prims 0 [.plus a n]) (.look (fun g => if hasSub g a ty then 1 else 0) fun h =>
        if h = 1 then .prims 0 [] else .typeC a false 0 false [ty] false)).run g =
      if hasSub (runPrims 0 g [.plus a n]) a ty then runPrims 0 g [.plus a n]
      else (EffI.typeC a false 0 false [ty] false).run (runPrims 0 g [.plus a n]) := by
  simp only [EffI.run]; split <;> simp_all [EffI.run, runPrims] <;> rfl

theorem amass_reference (player ty n key : Nat) (next : Option Nat → EffI) (g : Game) :
    let ready := (prepareArmy player ty).run g
    let chosen := chosenArmy ready player key
    (amassWithRef player ty n key next).run g =
      (next chosen).run ((amassDone player n).run ((amassChosen ty n chosen).run ready)) := by
  simp only [amassWithRef, EffI.run, ReplGame.lookL_run]
  cases chosenArmy ((prepareArmy player ty).run g) player key <;> rfl

/-- The completion event is emitted after the process even for zero
counters, and even if the process could not select an Army. -/
theorem amass_event (player ty n key : Nat) (g : Game) :
    ∃ process : Game, ((amassE player ty n key).run g).evs =
      process.evs ++ [.ext evTag [14, (player : Int), (n : Int)]] := by
  unfold amassE
  rw [amass_reference]
  exact ⟨_, rfl⟩

end CR.CovW3_W1c

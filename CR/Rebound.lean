import CR.GameMain
import CR.Dig

/-!
# 702.88 rebound: if cast from your HAND, on resolution exile it instead of the graveyard and
create a delayed trigger (603.7) "at the beginning of your next upkeep, you may cast it from exile
free". Cast from anywhere else (incl. the rebound cast itself) => normal graveyard.
-/
namespace CR.Reb

inductive From where | hand | exile | gy | other
deriving DecidableEq
inductive Z where | gy | exile
deriving DecidableEq

def resolveTo (castFrom : From) : Z := if castFrom == .hand then .exile else .gy

theorem hand_exiles : resolveTo .hand = .exile := rfl
/-- the free rebound cast comes from exile: it goes to the graveyard, so rebound happens once -/
theorem rebound_once : resolveTo .exile = .gy := rfl
theorem not_from_hand (f : From) (h : f ≠ .hand) : resolveTo f = .gy := by
  simp [resolveTo, h]
end CR.Reb

namespace CR.Rebound
open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

private def upkeepFor (view : GV) (player : Nat) : Event → Bool
  | .begin 1 active => view.onTurn active player
  | _ => false

/-- The recorded spell produces one delayed trigger on its controller's
first upkeep after resolution. Later upkeep events in the suffix consume
the scheduling condition even if the trigger itself was countered. -/
def reboundUpkeep (view : GV) (event : Event) : List (Nat × Nat) :=
  (view.ext reboundReceiptTag).filterMap fun
    | [.ofNat player, .ofNat id, .ofNat start] =>
      if upkeepFor view player event && (view.pls[player]?).any (fun p => !p.lost) &&
          !((view.evs.drop start).any (upkeepFor view player)) then some (player, id) else none
    | _ => none

theorem reboundUpkeep_single (view : GV) (event : Event) (player id start : Nat)
    (receipt : view.ext reboundReceiptTag = [[Int.ofNat player, Int.ofNat id, Int.ofNat start]])
    (upkeep : upkeepFor view player event = true)
    (live : (view.pls[player]?).any (fun p => !p.lost) = true) :
    reboundUpkeep view event =
      if (view.evs.drop start).any (upkeepFor view player) then [] else [(player, id)] := by
  unfold reboundUpkeep
  rw [receipt]
  cases prior : (view.evs.drop start).any (upkeepFor view player) <;>
    simp only [List.filterMap_cons, List.filterMap_nil, upkeep, live, prior, Bool.true_and,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]

def offerReboundCast (player id : Nat) : EffI :=
  .look (fun g => if liveP g player && (objById g id).any
    (fun o => o.zone == .exile && !o.p.nontrad) then 1 else 0) fun eligible =>
    if eligible == 1 then Dig.grantTo player id none else .prims 0 []

/-- Install a live rebound keyword flag and share one delayed-trigger
row among all registered flags. -/
def configureRebound (rules : Rules) (g : Game) (flag : Nat) : Option (Rules × Game) :=
  let configured := g.ext reboundConfigTag
  let index := (configured.head?.bind (·[1]?)).map Int.toNat |>.getD g.gT.length
  let effect := fun key =>
    if isGT key && ktJ key == index then offerReboundCast (ktC key) (ktX key) else rules.eff key
  if index < 64 ∧ rules.table.n ≤ 64 then
    let ext := fun tag => if tag == reboundConfigTag then
      ([Int.ofNat flag, Int.ofNat index] :: configured).eraseDups else g.ext tag
    some ({ rules with eff := effect },
      { g with gT := if configured.isEmpty then g.gT ++ [reboundUpkeep] else g.gT, ext })
  else none

theorem offerReboundCast_exiled (g : Game) (player id : Nat)
    (live : liveP g player = true)
    (found : (objById g id).any (fun o => o.zone == .exile && !o.p.nontrad) = true) :
    ((offerReboundCast player id).run g).fcast = g.fcast ++ [(player, id, none)] := by
  simp [offerReboundCast, EffI.run, live, found, Dig.grantTo]

theorem offerReboundCast_missing (g : Game) (player id : Nat) (missing : objById g id = none) :
    (offerReboundCast player id).run g = g := by
  simp [offerReboundCast, EffI.run, missing, runPrims]

#guard
  let p : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let spell : GO :=
    { zone := .stack, owner := 0, p :=
      { id := 2, ctrl := 0, name := 8, tough := 0, damage := 0, dt := false, legend := false,
        ctype := 1 <<< SB.CT.sorcery, kwp := [(333, 0), (333, 1)] } }
  let initial (source : Zone) : Game :=
    { objs := [spell], pls := [p, p], fresh := 3, evs := [.zone 1 2 source .stack, .cast 2 8 0] }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => { colored := {}, generic := 9 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false }
  (configureRebound rules (initial .hand) 333).any fun (registered, g) =>
    let s : WG := { g, stack := [(2, 0)] }
    let exits (g' : Game) := resolveSpellExit g' { s with g := g' } 2 .graveyard
    let resolved := exits g
    let declinedZone := (counterWG s 2).g
    let nonhand := exits { g with evs := (initial .exile).evs }
    let ordinaryRedirect : List Int := [-1, 0, 6, 2, ReplGame.zc .stack, ReplGame.zc .exile, 2,
      ReplGame.zc .hand, 0, -1, 0]
    let redirectRows := fun tag => if tag == ReplGame.rTag then [ordinaryRedirect] else g.ext tag
    let redirected := exits { g with ext := redirectRows }
    let prior := { resolved.g with evs := resolved.g.evs ++ [.begin 1 1] }
    let waiting := gtFires prior (.begin 1 0)
    let later := { prior with evs := prior.evs ++ [.begin 1 0] }
    let uses := waiting.head?.any (fun w => freeFor ((registered.eff w.ab).run prior) 0 3)
    (objById resolved.g 3).any (·.zone == .exile) &&
      (objById declinedZone 3).any (·.zone == .graveyard) &&
      (objById nonhand.g 3).any (·.zone == .graveyard) &&
      (objById redirected.g 3).any (·.zone == .hand) &&
      (redirected.g.ext reboundReceiptTag).isEmpty && waiting.length == 1 && uses &&
      (gtFires prior (.begin 1 1)).isEmpty && (gtFires later (.begin 1 0)).isEmpty

end CR.Rebound

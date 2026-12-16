import CR.Dig
import CR.TimeTravel
import CR.KwTrigGen

/-!
# GAP 184 (702.62a, 702.62c): suspend is a special action from hand allowed only when you
"could begin to cast" the card: same timing + prohibition checks as casting, evaluated
hypothetically (no cost paid). Haste lasts "until you lose control of the spell or the
permanent it becomes": one control-continuity flag spanning both objects.
-/
namespace CR.Suspend

structure Ctx where
  sorceryTiming : Bool   -- main phase, empty stack, your priority
  instantTiming : Bool   -- you have priority
  prohibited    : Bool   -- some effect says you can't cast it

def couldBeginCast (instantSpeed : Bool) (c : Ctx) : Bool :=
  !c.prohibited && (if instantSpeed then c.instantTiming else c.sorceryTiming)

def canSuspend (inHand instantSpeed : Bool) (c : Ctx) : Bool := inHand && couldBeginCast instantSpeed c

theorem suspend_respects_prohibition (h i : Bool) (c : Ctx) (hp : c.prohibited = true) :
    canSuspend h i c = false := by simp [canSuspend, couldBeginCast, hp]

theorem suspend_sorcery_timing (c : Ctx) (ht : c.sorceryTiming = false) : canSuspend true false c = false := by
  simp [canSuspend, couldBeginCast, ht]

/-- control history across the spell then the permanent: haste holds iff controller never changed -/
def hasteHolds (you : Nat) (ctrlHistory : List Nat) : Bool := ctrlHistory.all (· == you)

theorem haste_lost (you other : Nat) (h : other ≠ you) (pre post : List Nat) :
    hasteHolds you (pre ++ other :: post) = false := by
  simp [hasteHolds, List.all_eq_false]; intro _ e; exact absurd e h

end CR.Suspend

namespace CR.Suspend
open CR CR.Gm CR.GameValid CR.TimeTravel

/-- The keyword table handles individual upkeeps, the owner controlling
the trigger, and visibility of the card. -/
def upkeepRow (flag : Nat) : KT where
  flag := flag
  zone := .exile
  perPlayerBegin := true
  pat := fun _ o parameter event =>
    match event with
    | .begin 1 owner =>
      if owner = o.owner ∧ 0 < timeN o ∧ parameter < 1024 then some o.p.id else none
    | _ => none

/-- The last-counter trigger matches a time-counter removal from the
same exile identity. -/
def lastTimeRow (flag : Nat) : KT where
  flag := flag
  zone := .exile
  pat := fun _ o parameter event =>
    match event with
    | .ext tag [id] =>
      if tag = lastExileTimeTag ∧ id = (o.p.id : Int) ∧ parameter < 1024 then some o.p.id else none
    | _ => none

theorem upkeepRow_matches (flag parameter : Nat) (v : GV) (o : GO) (owner : Nat) :
    (upkeepRow flag).pat v o parameter (.begin 1 owner) =
      if owner = o.owner ∧ 0 < timeN o ∧ parameter < 1024 then some o.p.id else none := rfl

theorem lastTimeRow_matches (flag parameter : Nat) (v : GV) (o : GO) (parameterOK : parameter < 1024) :
    (lastTimeRow flag).pat v o parameter (lastExileTimeEvent o.p.id) = some o.p.id := by
  simp [lastTimeRow, lastExileTimeEvent, parameterOK]

theorem upkeep_suspends (g : Game) (o : GO) (j flag parameter : Nat) (member : o ∈ g.objs)
    (visible : downNow g o.p.id = false) (exiled : o.zone = .exile)
    (row : g.kwT[j]? = some (upkeepRow flag)) (ability : (flag, parameter) ∈ kwP6 g o)
    (time : 0 < timeN o) (parameterOK : parameter < 1024) :
    (⟨o.owner, (o.p.id, kwKey j parameter o.owner o.p.id)⟩ : Waiting (Nat × Nat)) ∈
      ktFires g (.begin 1 o.owner) := by
  simpa [trigCtl, exiled] using
    KwTrigGen.kt_fires_mem g (.begin 1 o.owner) o member visible (by simp [triggerFacePublic, exiled, publicZ]) j (upkeepRow flag) row exiled
      parameter ability o.p.id (by simp [upkeepRow_matches, time, parameterOK]) (by simp [triggerEventInRange])

theorem last_exile_time_triggers (g : Game) (o : GO) (j flag parameter : Nat) (member : o ∈ g.objs)
    (visible : downNow g o.p.id = false) (exiled : o.zone = .exile)
    (row : g.kwT[j]? = some (lastTimeRow flag)) (ability : (flag, parameter) ∈ kwP6 g o)
    (parameterOK : parameter < 1024) :
    (⟨o.owner, (o.p.id, kwKey j parameter o.owner o.p.id)⟩ : Waiting (Nat × Nat)) ∈
      ktFires g (lastExileTimeEvent o.p.id) := by
  simpa [trigCtl, exiled] using
    KwTrigGen.kt_fires_mem g (lastExileTimeEvent o.p.id) o member visible (by simp [triggerFacePublic, exiled, publicZ]) j (lastTimeRow flag) row exiled
      parameter ability o.p.id (lastTimeRow_matches _ _ _ _ parameterOK) (by simp [lastExileTimeEvent, lastExileTimeTag, triggerEventInRange])

private def countdown (flag owner id : Nat) : EffI :=
  .look (fun g => if (objById g id).any (fun o =>
      suspendedCard (fun x => (kwP6 g x).any (·.1 == flag)) g o && o.owner == owner) then 1 else 0)
    (fun ready => if ready = 1 then timeTravelOne (fun _ => true) owner (id, .remove)
      else .prims 0 [])

def suspendPermission (owner id : Nat) : EffI :=
  .look (fun g => if (objById g id).any (fun o => o.zone == .exile && o.owner == owner) then 1 else 0)
    (fun exiled => if exiled = 1 then Dig.grantTo owner id none else .prims 0 [])

theorem suspendPermission_exiled (g : Game) (owner id : Nat)
    (found : (objById g id).any (fun o => o.zone == .exile && o.owner == owner) = true) :
    ((suspendPermission owner id).run g).fcast = g.fcast ++ [(owner, id, none)] := by
  simp [suspendPermission, EffI.run, found, Dig.grantTo]

/-- Install the two triggers using the catalogue's parameterised Suspend keyword. -/
def configureSuspend (rules : Rules) (g : Game) (flag : Nat) : Option (Rules × Game) :=
  let upkeep := g.kwT.length
  let last := upkeep + 1
  let effect := fun key =>
    if isKT key && !isGT key && ktJ key == upkeep then countdown flag (ktC key) (ktX key)
    else if isKT key && !isGT key && ktJ key == last then suspendPermission (ktC key) (ktX key)
    else rules.eff key
  if last < 64 ∧ rules.table.n ≤ 64 then
    some ({ rules with eff := effect }, { g with
      kwT := g.kwT ++ [upkeepRow flag, lastTimeRow flag]
      ext := fun tag => if tag = suspendFlagTag then [[(flag : Int)]] else g.ext tag })
  else none

end CR.Suspend

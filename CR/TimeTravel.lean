import CR.KwImpendingLoop
import CR.KwStatus
import CR.ReplGame

/-!
# 701.56 time travel: for each permanent you control and each suspended card you own in exile
with a time counter, you may put one more time counter on it or remove one.
Choice per object: +1, -1, or 0 (skip). Objects without time counters are untouched.
-/
namespace CR.TT

def travel (tc : Nat → Nat) (ch : Nat → Int) : Nat → Nat :=
  fun x => if tc x = 0 then 0 else if ch x > 0 then tc x + 1 else if ch x < 0 then tc x - 1 else tc x

theorem no_counter_untouched (tc : Nat → Nat) (ch : Nat → Int) (x : Nat) (h : tc x = 0) : travel tc ch x = 0 := by
  simp [travel, h]

/-- changes by at most one -/
theorem at_most_one (tc : Nat → Nat) (ch : Nat → Int) (x : Nat) :
    travel tc ch x ≤ tc x + 1 ∧ tc x ≤ travel tc ch x + 1 := by
  unfold travel; split <;> (try split) <;> (try split) <;> omega

/-- can bring a suspended card with one counter to zero (it then triggers suspend's cast, 702.62) -/
theorem to_zero (tc : Nat → Nat) (ch : Nat → Int) (x : Nat) (h1 : tc x = 1) (hc : ch x = -1) : travel tc ch x = 0 := by
  simp [travel, h1, hc]
end CR.TT

/-! # 701.56: time travel on permanents and suspended cards -/
namespace CR.TimeTravel
open CR CR.Gm CR.GameValid

inductive Change where
  | add
  | remove
  deriving DecidableEq

abbrev Choice := Nat × Change

/-- 702.62b: a suspended card is face up in exile with Suspend and at
least one time counter. The card data supplies the Suspend ability. -/
def suspendedCard (hasSuspend : GO → Bool) (g : Game) (o : GO) : Bool :=
  !o.token && !o.copy && !downNow g o.p.id &&
    KwStatus.suspended (o.zone == .exile) (hasSuspend o) (timeN o)

def eligible (hasSuspend : GO → Bool) (player : Nat) (g : Game) (o : GO) : Bool :=
  (onBf o && !g.out.any (·.1 == o.p.id) && (ctlLive g o == player) && 0 < timeN o) ||
    (o.owner == player && suspendedCard hasSuspend g o)

private def changeTime (id n : Nat) : Change → GO → GO
  | .add => addTime id n
  | .remove => fun o => if o.p.id == id then { o with p := remC tkind n o.p } else o

private theorem changeTime_kept (id n : Nat) (change : Change) : Kept (changeTime id n change) := by
  cases change
  · exact addTime_kept id n
  · intro o
    simp only [changeTime]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The removal left an exiled card with no time counters. -/
def lastExileTimeTag : Nat := 114

def lastExileTimeEvent (id : Nat) : Event :=
  .ext lastExileTimeTag [(id : Int)]

private def exileTimeBook (id n : Nat) (change : Change) (g : Game) : Game :=
  match change with
  | .add => stampCounterKind { g with evs := g.evs ++ [.ctr id n] } id tkind
  | .remove =>
    let before := (objById g id).map timeN |>.getD 0
    let actual := min n before
    if actual = 0 then g else
      { g with evs := g.evs ++ [.ctr id (-(actual : Int))] ++
          (if actual = before then [lastExileTimeEvent id] else []) }

private theorem exileTimeBook_book (id n : Nat) (change : Change) :
    BookOnly (exileTimeBook id n change) := by
  intro g
  cases change
  · exact ⟨rfl, Nat.le_add_right _ _, rfl, rfl, rfl⟩
  · simp only [exileTimeBook]
    split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

private def adjustExileTime (id n : Nat) (change : Change) : EffI :=
  if n = 0 then .prims 0 [] else
    .gen (fun _ => changeTime id n change) (exileTimeBook id n change)
      (fun _ => changeTime_kept id n change) (exileTimeBook_book id n change)

private def timeInstruction (id : Nat) : Change → Prim
  | .add => .ctr id tkind 1
  | .remove => .unctr id tkind 1

private def exileTimeOutcome (id : Nat) : ReplOne.REv → EffI
  | .prim _ (.ctr _ _ n) => adjustExileTime id n .add
  | .prim _ (.unctr _ _ n) => adjustExileTime id n .remove
  | _ => .prims 0 []

private def exileTime (id : Nat) (change : Change) : EffI :=
  ReplGame.evT (fun _ => some (.prim 0 (timeInstruction id change)))
    (exileTimeOutcome id) (adjustExileTime id 1 change)

/-- On the battlefield use the normal counter instruction. In exile update
the card's own counters and emit the same counter event. -/
def timeTravelOne (hasSuspend : GO → Bool) (player : Nat) (choice : Choice) : EffI :=
  let (id, change) := choice
  .look (fun g =>
    match g.objs.find? (fun o => o.p.id == id && eligible hasSuspend player g o) with
    | none => 0
    | some o => if onBf o then 1 else 2) fun kind =>
    match kind, change with
    | 1, _ => .prims 0 [timeInstruction id change]
    | 2, _ => exileTime id change
    | _, _ => .prims 0 []

/-- Each selected identity is adjusted once. A player may choose zero objects. -/
def timeTravel (hasSuspend : GO → Bool) (player : Nat) (choices : List Choice) : EffI :=
  let rec applyChoices : List Choice → List Nat → EffI
    | [], _ => .prims 0 []
    | choice :: rest, seen =>
      if seen.contains choice.1 then applyChoices rest seen
      else .seq (timeTravelOne hasSuspend player choice) (applyChoices rest (choice.1 :: seen))
  applyChoices choices []

theorem timeTravelOne_ineligible (hasSuspend : GO → Bool) (player id : Nat) (change : Change)
    (g : Game) (missing :
      g.objs.find? (fun o => o.p.id == id && eligible hasSuspend player g o) = none) :
    (timeTravelOne hasSuspend player (id, change)).run g = g := by
  cases change <;> simp [timeTravelOne, EffI.run, missing, runPrims]

theorem exile_time_replacement (hasSuspend : GO → Bool) (player id : Nat) (change : Change)
    (g : Game) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == id && eligible hasSuspend player g x) = some o)
    (exiled : o.zone = .exile) :
    let ev := ReplOne.REv.prim 0 (timeInstruction id change)
    let written := ReplGame.wbF (fun _ => some ev) g
    (timeTravelOne hasSuspend player (id, change)).run g =
      match ReplGame.replG g ev with
      | none => written
      | some result => if ReplGame.enc result = ReplGame.enc ev then
          (adjustExileTime id 1 change).run written
          else (exileTimeOutcome id result).run written := by
  have route : (timeTravelOne hasSuspend player (id, change)).run g =
      (exileTime id change).run g := by
    cases change <;> simp [timeTravelOne, EffI.run, found, onBf, exiled]
  rw [route]
  simp [exileTime, ReplGame.evT_run]
  rfl

end CR.TimeTravel

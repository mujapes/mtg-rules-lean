import CR.GameValidAllP1
import CR.LifeGame

/-!
# 702.24 cumulative upkeep
At the beginning of your upkeep: put an age counter on it, then you may pay the cost once
per age counter; if you don't, sacrifice it (702.24a). Several instances share age counters (702.24b).
-/
namespace CR.Cum

structure S where
  age : Nat
  onBf : Bool := true

/-- `pay` = whether the player pays; returns the new state and the total paid (in cost units) -/
def upkeep (pay : Bool) (s : S) : S × Nat :=
  let a := s.age + 1
  if pay then ({ s with age := a }, a) else ({ s with age := a, onBf := false }, 0)

theorem cost_grows (s : S) : (upkeep true s).2 = s.age + 1 := rfl
theorem decline_sacrifices (s : S) : (upkeep false s).1.onBf = false := rfl

/-- total paid over k paid upkeeps from 0 counters = 1+2+...+k -/
def run : Nat → S → Nat
  | 0, _ => 0
  | k+1, s => (upkeep true s).2 + run k (upkeep true s).1

theorem run_total (k : Nat) : ∀ a, run k ⟨a, true⟩ * 2 = k * (2 * a + k + 1) := by
  induction k with
  | zero => intro a; simp [run]
  | succ k ih =>
    intro a; simp only [run, upkeep, ite_true]
    have := ih (a + 1)
    rw [Nat.add_mul, this]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm]; omega
/-! ## Cumulative upkeep with a life payment on the game machine -/

open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- The shared age-counter kind. The choice key identifies a payment
decision, not a private set of counters for that ability. -/
def ageKind : Nat := 5

def triggerAtUpkeep : GPat := fun o event =>
  onBf o && event == .begin (stepCode .upkeep) o.p.ctrl

private def sacrificeIfControlled (source player : Nat) : EffI :=
  .look (fun g => if (findBf g source).any (fun o => o.p.ctrl == player) then 1 else 0)
    fun controls => if controls = 1 then .sacrifice source else .prims source []

private def offerUpkeepLife (source player key perAge : Nat) : EffI :=
  .look (fun g => ctrsAt g source ageKind * perAge) fun amount =>
    let payments := [(player, amount)]
    .choose player key false 0 2
      (fun g option => option == 0 || CR.LifeG.simultaneousLifeLegal g source payments)
      fun selected =>
        if selected == 1 then CR.LifeG.paySimultaneousLife source payments
        else sacrificeIfControlled source player

/-- 702.24a: place an age counter through the ordinary replacement-aware
effect path, then pay life based on the actual counter total or sacrifice. -/
def cumulativeUpkeepLife (source player key perAge : Nat) : EffI :=
  .look (fun g => if (findBf g source).isSome then 1 else 0) fun present =>
    if present = 1 then .seq (.prims source [.ctr source ageKind 1])
      (offerUpkeepLife source player key perAge)
    else .prims source []

/-- Route a resolving instance to its recorded controller, even if
control of the source changed after the ability went on the stack. -/
def cumulativeUpkeepForEntry (entry : Nat × Nat) (key perAge : Nat) : EffI :=
  ReplGame.lookL (fun g => (resolvingAbilityController g entry).toList) fun
    | [player] => cumulativeUpkeepLife entry.1 player key perAge
    | _ => .prims entry.1 []

theorem cumulativeUpkeepForEntry_controller (g : Game) (entry : Nat × Nat)
    (key perAge player : Nat) (recorded : resolvingAbilityController g entry = some player) :
    (cumulativeUpkeepForEntry entry key perAge).run g =
      (cumulativeUpkeepLife entry.1 player key perAge).run g := by
  simp [cumulativeUpkeepForEntry, ReplGame.lookL_run, recorded]

/-- Install a cumulative-upkeep keyword row. Its parameter is the
amount of life per age counter and its key retains the trigger controller. -/
def cumulativeLifeRow (flag : Nat) : KT where
  flag := flag
  perPlayerBegin := true
  pat := fun _ o amount event =>
    if amount < 1024 && triggerAtUpkeep o event then some o.p.id else none

def configureCumulativeLife (rules : Rules) (g : Game) (flag : Nat)
    (choice : Game → Nat × Nat → Nat) : Option (Rules × Game) :=
  let index := g.kwT.length
  let effect := fun key =>
    if isKT key && !isGT key && ktJ key == index then
      .look (fun board => choice board key) fun selected =>
        cumulativeUpkeepLife key.1 (ktC key) selected (ktP key)
    else rules.eff key
  if index < 64 ∧ rules.table.n ≤ 64 then
    some ({ rules with eff := effect }, { g with kwT := g.kwT ++ [cumulativeLifeRow flag] })
  else none

theorem cumulativeLifeRow_matches (flag amount : Nat) (g : Game) (o : GO)
    (valid : amount < 1024) (present : onBf o = true) :
    (cumulativeLifeRow flag).pat g.view o amount (.begin (stepCode .upkeep) o.p.ctrl) = some o.p.id := by
  simp [cumulativeLifeRow, triggerAtUpkeep, valid, present]

theorem triggerAtUpkeep_controller (o : GO) (battlefield : onBf o = true) :
    triggerAtUpkeep o (.begin (stepCode .upkeep) o.p.ctrl) = true := by
  simp [triggerAtUpkeep, battlefield]

theorem cumulativeUpkeepLife_gone (g : Game) (source player key perAge : Nat)
    (absent : findBf g source = none) : (cumulativeUpkeepLife source player key perAge).run g = g := by
  simp [cumulativeUpkeepLife, absent, EffI.run, runPrims]

/-- 702.24b: each instance prices its offer from the same permanent's
actual total, after that instance has placed its own age counter. -/
theorem cumulativeUpkeepLife_counts_placed (g : Game) (source player key perAge : Nat)
    (present : (findBf g source).isSome = true) :
    (cumulativeUpkeepLife source player key perAge).run g =
      (offerUpkeepLife source player key perAge).run (prim source g (.ctr source ageKind 1)) := by
  simp [cumulativeUpkeepLife, present, EffI.run, runPrims]

private def upkeepExample (choice life : Nat) : Game :=
  let p : SB.Perm :=
    { id := 1, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false,
      legend := false, ctrs := [ageKind] }
  let player : SB.Pl := { life, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .battlefield, p }], pls := [player], fresh := 2, picks := fun _ => choice }

#guard
  let first := (cumulativeUpkeepLife 1 0 5 2).run (upkeepExample 1 20)
  let second := (cumulativeUpkeepLife 1 0 6 1).run first
  (ctrsAt first 1 ageKind, lifeV first 0, ctrsAt second 1 ageKind, lifeV second 0) ==
    (2, 16, 3, 13)

#guard
  let result := (cumulativeUpkeepLife 1 0 5 2).run (upkeepExample 1 3)
  (findBf result 1).isNone && (objById result 3).any (·.zone == .graveyard) &&
    lifeV result 0 == 3

private def cumulativeRulesExample : Rules :=
  { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
    cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => true,
    ab := fun _ => [], mab := fun _ => [], main := true }

#guard
  let g := upkeepExample 1 20
  let source := { g with pls := g.pls ++ g.pls, objs := g.objs.map (fun o =>
    { o with p := { o.p with kwp := [(260, 2), (260, 1)] } }) }
  (configureCumulativeLife cumulativeRulesExample source 260 (fun _ _ => 5)).any fun (rules, board) =>
    let waiting := fires rules.abil board board (.begin (stepCode .upkeep) 0)
    let priority : PS :=
      { s := { g := board, stack := waiting.map (·.ab) }, active := 0, holder := 1, passes := 1 }
    let c : CS := { ps := priority, pools := [{}, {}] }
    let resolve := (TMove.base .pass).applyT rules (fun _ => none) (fun _ => none)
      (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    let after := (resolve c).ps.s.g
    waiting.length == 2 && ctrsAt after 1 ageKind == 2 && lifeV after 0 == 16

end CR.Cum

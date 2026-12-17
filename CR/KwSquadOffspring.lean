import CR.KwAddPaid
import CR.PopulateLoop
/-!
# 702.157 squad and 702.175 offspring on the loop (R30)

Both are additional costs (601.2b) whose effect comes from an ETB trigger of the permanent the spell
becomes: "When this creature enters, if its squad cost was paid, create a token that's a copy of it
for each time its squad cost was paid" (702.157a) and "When this permanent enters, if its offspring
cost was paid, create a token that's a copy of it, except it's 1/1" (702.175a). R30 made both
readable on the loop: the costs paid are remembered per spell (Game.addp, KwAddPaid: the permanent
finds its spell through the zone event, 400.7) and EffI.tokenOf creates a token from a profile read
at resolution (PopulateLoop).
* selfCopy: the copiable values of the permanent as it is now (707.2, SB.Perm.reborn)
* squadE / squad_zero / squad_fresh: one copy per time paid (paidTimes), none if unpaid; each
  copy is a new object (the object counter advances once per token)
* offE / off_unpaid / off_paid / off_one_one: one 1/1 copy iff the offspring cost was paid
* 603.4: the "if ... was paid" condition is read as the trigger resolves (the effect reads the game)
-/
namespace CR.KwSquadOffspring
open CR CR.Gm CR.GameValid CR.GameValidAll CR.KwAddPaid

/-- 707.2: the token copy's profile: the permanent's copiable values as a new object -/
def selfCopy (n : Nat) (g : Game) : Option SB.Perm :=
  (g.objs.find? (fun o => o.p.id == n && onBf o)).map (fun o => o.p.reborn)

/-- n tokenOf instructions in sequence -/
def repeatE (e : EffI) : Nat → EffI
  | 0 => .prims 0 []
  | k + 1 => .seq e (repeatE e k)

/-- 702.157a: squad cost index j on permanent n -/
def squadE (n j : Nat) : EffI := .look (fun g => paidTimes g n j) (repeatE (.tokenOf (selfCopy n)))

/-- 702.175a: offspring cost index j on permanent n: the copy is 1/1 -/
def offE (n j : Nat) : EffI :=
  .look (fun g => if permPaid g n j then 1 else 0) (fun b => if b = 1 then .tokenOf (fun g => (selfCopy n g).map (fun p => { p with power := 1, tough := 1 })) else .prims 0 [])

def squadTriggerFlag : Nat := 272
def offspringTriggerFlag : Nat := 273

/-- The keyword parameter is the index of its own additional cost.
An entry triggers only when its originating spell paid that index. -/
def paidEntryTrigger (flag : Nat) : KT where
  flag := flag
  pat := fun view permanent index event =>
    match event with
    | .zone spell entered .stack .battlefield =>
      if entered == permanent.p.id && (view.paidAdditions spell).contains index then some index else none
    | _ => none

def squadTrigger : KT := paidEntryTrigger squadTriggerFlag
def offspringTrigger : KT := paidEntryTrigger offspringTriggerFlag

theorem paid_entry_trigger_matches_own_index (flag : Nat) (view : GV) (o : GO) (spell index : Nat) :
    (paidEntryTrigger flag).pat view o index (.zone spell o.p.id .stack .battlefield) =
      if (view.paidAdditions spell).contains index then some index else none := by
  simp [paidEntryTrigger]

/-- Dispatch the registered ability by its keyword row and the cost
index carried by its stack entry. -/
def entryPaymentEffect (key : Nat × Nat) (otherwise : EffI) : EffI :=
  if isKT key && !isGT key then
    .look (fun g => (g.kwT[ktJ key]?.map (·.flag)).getD 0) fun flag =>
      if flag == squadTriggerFlag then squadE key.1 (ktX key)
      else if flag == offspringTriggerFlag then offE key.1 (ktX key)
      else otherwise
  else otherwise

def withEntryPaymentEffects (rules : Rules) : Rules :=
  { rules with eff := fun key => entryPaymentEffect key (rules.eff key) }

theorem repeat_zero_run (e : EffI) (g : Game) : (repeatE e 0).run g = g := by
  simp [repeatE, EffI.run, runPrims]

/-- THEOREM (702.157a): squad cost never paid: no token -/
theorem squad_zero (n j : Nat) (g : Game) (h : paidTimes g n j = 0) : (squadE n j).run g = g := by
  simp [squadE, EffI.run, h, repeat_zero_run]

/-- each tokenOf copy of a permanent that is there advances the object counter by one -/
theorem tokenOf_fresh (n : Nat) (g : Game) (p : SB.Perm) (h : selfCopy n g = some p) :
    ((EffI.tokenOf (selfCopy n)).run g).fresh = g.fresh + 1 := by
  simp [EffI.run, h, create]

/-- THEOREM (702.157a, 111.1): one paid time with the permanent there: exactly one new token -/
theorem squad_one (n j : Nat) (g : Game) (p : SB.Perm) (h1 : paidTimes g n j = 1) (hc : selfCopy n g = some p) :
    ((squadE n j).run g).fresh = g.fresh + 1 := by
  simp [squadE, EffI.run, h1, repeatE, hc, create, runPrims]

private theorem selfCopy_create (n : Nat) (g : Game) (made copy : SB.Perm)
    (present : selfCopy n g = some copy) : selfCopy n (create g made) = some copy := by
  unfold selfCopy at present ⊢
  cases found : g.objs.find? (fun o => o.p.id == n && onBf o) with
  | none => simp [found] at present
  | some source =>
    simp only [create, List.find?_append, found, Option.some_or]
    simpa only [found] using present

private theorem repeat_selfCopy_fresh (n times : Nat) (g : Game) (copy : SB.Perm)
    (present : selfCopy n g = some copy) :
    ((repeatE (.tokenOf (selfCopy n)) times).run g).fresh = g.fresh + times := by
  induction times generalizing g with
  | zero => simp [repeatE, EffI.run, runPrims]
  | succ times next =>
    simp only [repeatE, EffI.run, present]
    rw [next (create g copy) (selfCopy_create n g copy copy present)]
    simp [create, Nat.add_comm, Nat.add_left_comm]

/-- 702.157b: each trigger creates as many tokens as were paid for its
own squad instance, regardless of payments for the other instances. -/
theorem squad_fresh (n j : Nat) (g : Game) (copy : SB.Perm) (present : selfCopy n g = some copy) :
    ((squadE n j).run g).fresh = g.fresh + paidTimes g n j := by
  simpa only [squadE, EffI.run] using repeat_selfCopy_fresh n (paidTimes g n j) g copy present

#guard
  let body : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false,
      name := 10, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature,
      kwp := [(ckSquad, 2), (ckEvoke, 9), (ckBuyback, 1), (ckSquad, 3)] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let board : Game := { objs := [{ zone := .hand, p := body }], pls := [player, player], fresh := 2 }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun _ => { colored := {}, generic := 1 },
      adds := fun _ => [{ colored := {}, generic := 1 }],
      sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true }
  let ps : PS := { s := { g := board }, active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{ c := 8 }, {}] } } }
  let play := fcstep rules (fun _ => none) (fun _ => none) (fun _ => .battlefield)
    (fun _ => []) (fun _ _ => true) {} false
  let cast := play start (.castC 1 0 0 [] none [1, 1, 3])
  let refused := play start (.castC 1 0 0 [] none [2, 2])
  let after := (play (play cast (.m .pass)) (.m .pass)).cc.c.ps.s.g
  let first := (squadE 3 1).run after
  let second := (squadE 3 3).run first
  cast.cc.c.ps.s.stack == [(2, 0)] &&
    (cast.cc.c.pools.head?).any (·.c == 0) &&
    refused.cc.c.ps.s.stack.isEmpty &&
    paidTimes after 3 1 == 2 && paidTimes after 3 3 == 1 && paidTimes after 3 2 == 0 &&
    first.fresh == after.fresh + 2 && second.fresh == first.fresh + 1

/-- THEOREM (702.175a): offspring cost not paid: nothing -/
theorem off_unpaid (n j : Nat) (g : Game) (h : permPaid g n j = false) : (offE n j).run g = g := by
  simp [offE, EffI.run, h, runPrims]

/-- THEOREM (702.175a): offspring cost paid and the permanent there: exactly one token, a 1/1 copy -/
theorem off_paid (n j : Nat) (g : Game) (p : SB.Perm) (h : permPaid g n j = true) (hc : selfCopy n g = some p) :
    (offE n j).run g = create g { p with power := 1, tough := 1 } := by
  simp [offE, EffI.run, h, hc]

#guard
  let body : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, power := 2, damage := 0, dt := false, legend := false,
      name := 10, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature,
      kwp := [(ckSquad, 2), (ckOffspring, 1), (ckSquad, 3), (ckOffspring, 1),
              (squadTriggerFlag, 0), (offspringTriggerFlag, 1),
              (squadTriggerFlag, 2), (offspringTriggerFlag, 3)] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let board : Game := {
    objs := [{ zone := .hand, p := body }]
    pls := [player, player]
    fresh := 2
    kwT := [squadTrigger, offspringTrigger] }
  let base : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun _ => { colored := {}, generic := 1 }, sorc := fun _ => true
      ab := fun _ => [], mab := fun _ => [], main := true }
  let ps : PS := { s := { g := board }, active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{ c := 9 }, {}] } } }
  let play := fcstep (withEntryPaymentEffects base) (fun _ => none) (fun _ => none)
    (fun _ => .battlefield) (fun _ => []) (fun _ _ => true) {} false
  let cast := play start (.castC 1 0 0 [] none [0, 0, 2, 3])
  let resolve (s : FC) := play (play s (.m .pass)) (.m .pass)
  let entered := resolve cast
  let indices := entered.cc.c.ps.s.stack.map ktX
  let after := resolve (resolve (resolve entered))
  let tokens := (after.cc.c.ps.s.g.objs.filter (fun o => o.token && onBf o)).map (·.p)
  indices.length == 3 && indices.contains 0 && indices.contains 2 && indices.contains 3 &&
    !(indices.contains 1) && after.cc.c.ps.s.stack.isEmpty &&
    tokens.length == 4 && (tokens.filter (fun p => p.power == 1 && p.tough == 1)).length == 1

end CR.KwSquadOffspring

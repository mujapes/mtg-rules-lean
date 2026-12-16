import CR.GameEff
import CR.ReplGame
import CR.TeamR104
import CR.LinkedLoop
/-!
# 119 Life on the real Game (GameEff primitives)

* 119.2 / 120.3a  damage dealt to a player makes that player lose that much life (and the loss
                  is a life-change event, so "whenever a player loses life" sees it, 119.9)
* 119.3  gaining / losing life adjusts the total by exactly that amount
* 119.5  "your life total becomes N": the player gains or loses the difference; that is a normal
         gain or loss event (setting to the same total is no event at all)
* 119.3 / 101.3  only that player's life changes
-/
namespace CR.LifeG
open CR CR.Gm CR.GameValid

/-- the life total of seat pl (0 for a seat that does not exist) -/
def lifeG (g : Game) (pl : Nat) : Int := match g.pls[pl]? with | some p => p.life | none => 0

theorem lifeG_setLife (g : Game) (pl : Nat) (d : Int) (h : pl < g.pls.length) :
    lifeG (setLife g pl d) pl = lifeG g pl + d := by
  simp [lifeG, setLife, List.getElem?_modify, List.getElem?_eq_getElem h]

theorem lifeG_setLife_other (g : Game) (pl q : Nat) (d : Int) (hq : q ≠ pl) :
    lifeG (setLife g pl d) q = lifeG g q := by
  simp only [lifeG, setLife, List.getElem?_modify]
  simp [Ne.symm hq]

/-- 119.3: gaining or losing d life changes the total by exactly d -/
theorem life_adjusts (src : Nat) (g : Game) (pl : Nat) (d : Int) (h : pl < g.pls.length) (hl : liveP g pl = true) :
    lifeG (prim src g (.life pl d)) pl = lifeG g pl + d := by
  by_cases hd : d = 0
  · subst hd; simp [prim]
  · rw [life_seated src g pl d hl]; simp only [hd, if_false]; exact lifeG_setLife g pl d h

/-- 119.3: nobody else's life changes -/
theorem life_other (src : Nat) (g : Game) (pl q : Nat) (d : Int) (hq : q ≠ pl) :
    lifeG (prim src g (.life pl d)) q = lifeG g q := by
  by_cases hd : d = 0
  · simp [prim, hd]
  · by_cases hv : liveP g pl
    · rw [life_seated src g pl d hv]; simp only [hd, if_false]; exact lifeG_setLife_other g pl q d hq
    · simp [prim, hv]

/-- 119.9: a non-zero gain or loss is exactly one life-change event -/
theorem life_event (src : Nat) (g : Game) (pl : Nat) (d : Int) (hd : d ≠ 0) (hl : liveP g pl = true) :
    (prim src g (.life pl d)).evs = g.evs ++ [.lifeChg pl d] := by
  simp [prim, hd, hl, setLife]

/-- 119.2 / 120.3a: n > 0 damage to a player: that much life is lost, as a damage event followed
by the life-loss event -/
theorem damage_loses_life (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) (hn : 0 < n)
    (h : pl < g.pls.length) (hl : liveP g pl = true) :
    lifeG (prim src g (.dmgPl pl n cmb)) pl = lifeG g pl - n ∧
    (prim src g (.dmgPl pl n cmb)).evs = g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] := by
  have hn' : n ≠ 0 := by omega
  refine ⟨?_, by simp [prim, hn', hl]⟩
  have := lifeG_setLife g pl (-(n : Int)) h
  have e := cdmPls_get g src pl n cmb (setLife g pl (-(n : Int))).pls pl
  have hx : lifeG (cdmRec g src pl n cmb (setLife g pl (-(n : Int)))) pl = lifeG (setLife g pl (-(n : Int))) pl := by
    simp only [lifeG, cdmRec_eq]
    cases h1 : (cdmPls g src pl n cmb (setLife g pl (-(n : Int))).pls)[pl]? <;>
      cases h2 : (setLife g pl (-(n : Int))).pls[pl]? <;> rw [h1, h2] at e <;> simp at e ⊢ <;> exact e.1
  rw [dmgPl_seated src g pl n cmb hl]; simp only [hn', if_false]
  rw [show lifeG { cdmRec g src pl n cmb (setLife g pl (-(n : Int))) with evs := g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] } pl
      = lifeG (cdmRec g src pl n cmb (setLife g pl (-(n : Int)))) pl from rfl, hx, this]
  omega

/-- 119.5: "pl's life total becomes n" -/
def setTo (src : Nat) (g : Game) (pl : Nat) (n : Int) : Game := prim src g (.life pl (n - lifeV g pl))

/-- 119.5: resolve the life change through the ordinary replacement pipeline. -/
def setToE (src pl : Nat) (n : Int) : EffI :=
  .look (fun g => ReplGame.i2s (n - lifeV g pl)) fun sign =>
    .look (fun g => (n - lifeV g pl).natAbs) fun amount =>
      .prims src [.life pl (ReplGame.si2 sign amount)]

theorem setToE_run (src pl : Nat) (n : Int) (g : Game) :
    (setToE src pl n).run g = setTo src g pl n := by
  simp [setToE, EffI.run, runPrims, setTo, ReplGame.si2_i2s]

theorem setTo_shared (src : Nat) (g : Game) (pl : Nat) (n : Int) :
    shared (setTo src g pl n) = shared g := by
  simp only [setTo, prim]
  split <;> rfl

/-- 119.5 and 810.9c: the visible total ends at the requested value when the
ordinary gain or loss is applied. -/
theorem setTo_total (src : Nat) (g : Game) (pl : Nat) (n : Int) (h : pl < g.pls.length) (hl : liveP g pl = true) :
    lifeV (setTo src g pl n) pl = n := by
  by_cases hd : n - lifeV g pl = 0
  · simpa [setTo, hd, prim] using (show lifeV g pl = n by omega)
  rw [lifeV, setTo_shared]
  split
  · rename_i hs
    have read : lifeV g pl = teamLife g pl := by simp [lifeV, hs]
    have step := TeamR104.life_shared (src := src) hl hd pl
    change teamLife (prim src g (.life pl (n - lifeV g pl))) pl = n
    rw [step, if_pos rfl]
    omega
  · rename_i hs
    have raw (s : Game) : lifeG s pl = (s.pls[pl]?.map (·.life)).getD 0 := by
      unfold lifeG
      cases s.pls[pl]? <;> rfl
    have read : lifeV g pl = lifeG g pl := by simp [lifeV, hs, raw]
    rw [← raw, setTo, life_adjusts src g pl _ h hl]
    omega

/-- 810.9c: setting a teammate’s life applies the delta to the shared total. -/
theorem setToE_team_total (src pl : Nat) (n : Int) (g : Game)
    (hs : shared g = true) (hl : liveP g pl = true) :
    teamLife ((setToE src pl n).run g) pl = n := by
  rw [setToE_run]
  simpa [lifeV, setTo_shared, hs] using setTo_total src g pl n (TeamR103.liveP_lt hl) hl

/-- 119.5: it is a gain (n above the total) or a loss (n below) of the difference: one ordinary
life-change event, so gain/loss triggers and replacements see it like any other -/
theorem setTo_event (src : Nat) (g : Game) (pl : Nat) (n : Int) (hn : n ≠ lifeV g pl) (hl : liveP g pl = true) :
    (setTo src g pl n).evs = g.evs ++ [.lifeChg pl (n - lifeV g pl)] :=
  life_event src g pl _ (by omega) hl

/-- 119.5: setting the total to what it already is: no gain, no loss, nothing happens -/
theorem setTo_same (src : Nat) (g : Game) (pl : Nat) : setTo src g pl (lifeV g pl) = g := by
  simp [setTo, prim]

theorem setTo_other (src : Nat) (g : Game) (pl q : Nat) (n : Int) (hq : q ≠ pl) :
    lifeG (setTo src g pl n) q = lifeG g q := life_other src g pl q _ hq

/-- 119.3 in sequence (608.2c): two changes add up -/
theorem life_twice (src : Nat) (g : Game) (pl : Nat) (a b : Int) (h : pl < g.pls.length) (hv : liveP g pl = true) :
    lifeG (prim src (prim src g (.life pl a)) (.life pl b)) pl = lifeG g pl + a + b := by
  have hl : pl < (prim src g (.life pl a)).pls.length := by
    by_cases ha : a = 0
    · simpa [prim, ha, hv] using h
    · simpa [prim, ha, hv, setLife] using h
  have hv' : liveP (prim src g (.life pl a)) pl = true := by
    by_cases ha : a = 0 <;> simp_all [prim, liveP, setLife, List.getElem?_modify]
  rw [life_adjusts src _ pl b hl hv', life_adjusts src g pl a h hv]

private def encodeLifeDeltas (deltas : List (Nat × Int)) : List Nat :=
  deltas.flatMap fun (seat, delta) => [seat, ReplGame.i2s delta, delta.natAbs]

private def decodeLifeDeltas : List Nat → List Prim
  | seat :: sign :: amount :: rest => .life seat (ReplGame.si2 sign amount) :: decodeLifeDeltas rest
  | _ => []

private theorem decode_life_deltas (deltas : List (Nat × Int)) :
    decodeLifeDeltas (encodeLifeDeltas deltas) = deltas.map (fun (seat, delta) => .life seat delta) := by
  induction deltas with
  | nil => rfl
  | cons item rest ih =>
    cases item
    simp only [encodeLifeDeltas, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [decodeLifeDeltas, ReplGame.si2_i2s]
    congr 1

private def applyLifeDeltas (source : Nat) (deltas : Game → List (Nat × Int)) : EffI :=
  ReplGame.lookL (fun g => encodeLifeDeltas (deltas g))
    fun data => .prims source (decodeLifeDeltas data)

private theorem apply_life_deltas_run (source : Nat) (deltas : Game → List (Nat × Int)) (g : Game) :
    (applyLifeDeltas source deltas).run g =
      runPrims source g ((deltas g).map (fun (seat, delta) => .life seat delta)) := by
  unfold applyLifeDeltas
  rw [ReplGame.lookL_run, decode_life_deltas]
  rfl

private def liveLifeSeats (g : Game) : List Nat :=
  (List.range g.pls.length).filter (liveP g)

def chooseLifeTeamMember (g : Game) (key team : Nat) : Option Nat :=
  let candidates := (liveLifeSeats g).filter (fun seat => teamOf g seat == team)
  candidates.head?.bind (fun representative => Choice.choosePlayerRef g representative key candidates)

theorem chosen_life_team_member (g : Game) (key team player : Nat)
    (chosen : chooseLifeTeamMember g key team = some player) :
    liveP g player = true ∧ teamOf g player = team := by
  obtain ⟨representative, _, selected⟩ := Option.bind_eq_some_iff.mp chosen
  have member := Choice.choosePlayerRef_member g representative key player _ selected
  have teamMember := List.mem_filter.mp member
  exact ⟨(List.mem_filter.mp teamMember.1).2, beq_iff_eq.mp teamMember.2⟩

/-- 810.9d: when setting every player's life, each shared team
chooses one member to receive that team's life change. -/
def setEachLifeRecipients (g : Game) (key : Nat) : List Nat :=
  let live := liveLifeSeats g
  if shared g then ((live.map (teamOf g)).eraseDups).filterMap (chooseLifeTeamMember g key)
  else live

def setEachLifeTotal (source key : Nat) (total : Game → Int) : EffI :=
  applyLifeDeltas source fun g =>
    (setEachLifeRecipients g key).map fun player => (player, total g - lifeV g player)

theorem set_each_life_run (source key : Nat) (total : Game → Int) (g : Game) :
    (setEachLifeTotal source key total).run g =
      runPrims source g ((setEachLifeRecipients g key).map fun player => .life player (total g - lifeV g player)) := by
  unfold setEachLifeTotal
  rw [apply_life_deltas_run]
  simp [List.map_map, Function.comp_def]

/-- 810.9f: a redistribution uses each team's life total at most once
and assigns only the values that were selected before the effect. -/
def redistributionLegal (g : Game) (assignments : List (Nat × Int)) : Bool :=
  let players := assignments.map Prod.fst
  let groups := if shared g then players.map (teamOf g) else players
  players.all (liveP g) && decide groups.Nodup &&
    (players.map (lifeV g)).isPerm (assignments.map Prod.snd)

theorem redistribution_team_unique (g : Game) (assignments : List (Nat × Int))
    (together : shared g = true) (legal : redistributionLegal g assignments = true) :
    (assignments.map (fun (player, _) => teamOf g player)).Nodup := by
  simp only [redistributionLegal, together, ite_true, Bool.and_eq_true, decide_eq_true_eq] at legal
  simpa [List.map_map, Function.comp_def] using legal.1.2

private def lifeDeltaAllowed (source : Nat) (g : Game) (player : Nat) (delta : Int) : Bool :=
  delta == 0 || !ReplGame.costProhibited g (.prim source (.life player delta))

def redistributionAllowed (source : Nat) (g : Game) (assignments : List (Nat × Int)) : Bool :=
  redistributionLegal g assignments &&
    assignments.all (fun (player, total) => lifeDeltaAllowed source g player (total - lifeV g player))

def redistributeLife (source : Nat) (assignments : List (Nat × Int)) : EffI :=
  applyLifeDeltas source fun g =>
    if redistributionAllowed source g assignments then
      assignments.map (fun (player, total) => (player, total - lifeV g player))
    else []

theorem prohibited_redistribution_unchanged (source : Nat) (assignments : List (Nat × Int)) (g : Game)
    (illegal : redistributionAllowed source g assignments = false) :
    (redistributeLife source assignments).run g = g := by
  unfold redistributeLife
  rw [apply_life_deltas_run]
  simp [illegal, runPrims]

theorem illegal_redistribution_unchanged (source : Nat) (assignments : List (Nat × Int)) (g : Game)
    (illegal : redistributionLegal g assignments = false) :
    (redistributeLife source assignments).run g = g :=
  prohibited_redistribution_unchanged source assignments g (by simp [redistributionAllowed, illegal])

private def lifeExchangeAssignments (g : Game) (first second : Nat) : List (Nat × Int) :=
  [(first, lifeV g second), (second, lifeV g first)]

/-- 701.12c: read both totals before committing any life changes.
Both directions must be legal, and a shared team supplies at most one total. -/
def exchangeLifeTotals (source first second : Nat) : EffI :=
  applyLifeDeltas source fun g =>
    let assignments := lifeExchangeAssignments g first second
    if redistributionAllowed source g assignments then
      assignments.map (fun (player, total) => (player, total - lifeV g player))
    else []

theorem exchange_life_run (source first second : Nat) (g : Game) :
    (exchangeLifeTotals source first second).run g =
      (redistributeLife source (lifeExchangeAssignments g first second)).run g := by
  unfold exchangeLifeTotals redistributeLife
  rw [apply_life_deltas_run, apply_life_deltas_run]

theorem exchange_life_teammates (source first second : Nat) (g : Game)
    (together : shared g = true) (sameTeam : teamOf g first = teamOf g second) :
    (exchangeLifeTotals source first second).run g = g := by
  rw [exchange_life_run]
  apply illegal_redistribution_unchanged
  simp [redistributionLegal, lifeExchangeAssignments, together, sameTeam]

theorem exchange_life_prohibited (source first second : Nat) (g : Game)
    (blocked : ReplGame.costProhibited g (.prim source (.life first (lifeV g second - lifeV g first))) = true)
    (different : lifeV g second ≠ lifeV g first) :
    (exchangeLifeTotals source first second).run g = g := by
  rw [exchange_life_run]
  apply prohibited_redistribution_unchanged
  have nonzero : lifeV g second - lifeV g first ≠ 0 := by omega
  simp [redistributionAllowed, lifeExchangeAssignments, lifeDeltaAllowed, blocked, nonzero]

private def paymentPool (g : Game) (player : Nat) : Nat :=
  if shared g then teamOf g player else player

def simultaneousLifeDue (g : Game) (payments : List (Nat × Nat)) (player : Nat) : Nat :=
  ((payments.filter (fun (seat, _) => paymentPool g seat == paymentPool g player)).map
    Prod.snd).sum

/-- 810.9b: check every positive payment against the entire pool's
obligation and the payer's restrictions before performing any loss. -/
def simultaneousLifeLegal (g : Game) (source : Nat) (payments : List (Nat × Nat)) : Bool :=
  payments.all fun (player, amount) =>
    amount == 0 || (liveP g player &&
      decide ((simultaneousLifeDue g payments player : Int) ≤ lifeV g player) &&
      !ReplGame.costProhibited g (.prim source (.life player (-(amount : Int)))))

theorem simultaneous_life_bounded (g : Game) (source : Nat) (payments : List (Nat × Nat))
    (legal : simultaneousLifeLegal g source payments = true)
    (member : (player, amount) ∈ payments) (positive : amount ≠ 0) :
    (simultaneousLifeDue g payments player : Int) ≤ lifeV g player := by
  have check := (List.all_eq_true.mp legal) _ member
  simp [positive, Bool.and_eq_true] at check
  exact check.1.2

def paySimultaneousLife (source : Nat) (payments : List (Nat × Nat)) : EffI :=
  applyLifeDeltas source fun g =>
    if simultaneousLifeLegal g source payments then
      payments.map (fun (player, amount) => (player, -(amount : Int)))
    else []

private def entryLifePayment (source player amount slot key : Nat) (enter : EffI) : EffI :=
  let payments := [(player, amount)]
  .choose player key false 0 2
    (fun g option => option == 0 || (simultaneousLifeLegal g source payments &&
      (objById g source).any (fun o => o.zone != .stack && canMoveCardIn g .battlefield o)))
    fun selected =>
      if selected == 1 then
        .seq (paySimultaneousLife source payments)
          (.bind enter fun permanent =>
            .look (fun g => if (findBf g permanent).isSome then 1 else 0) fun entered =>
              if entered == 1 then LinkedLoop.record permanent (.printed slot) amount
              else .prims source [])
      else enter

/-- An effect that puts a card onto the battlefield can offer its
linked life payment as part of the entry. If replacement sends the card
elsewhere, there is no entry payment or linked receipt. -/
def moveWithLinkedLifePayment (source player amount slot key : Nat) : EffI :=
  let move := ReplGame.evMove source .battlefield
  let decode := ReplGame.dkG (fun i z => .move i z) (fun _ => .prims source [])
  ReplGame.evT move
    (fun event => match event with
      | .move id _ .battlefield entry =>
        let payer := if 0 < entry.ctl then entry.ctl - 1 else player
        entryLifePayment id payer amount slot key (decode event)
      | _ => decode event)
    (entryLifePayment source player amount slot key (.move source .battlefield))

private def entryPaymentExample (life : Int) : Game :=
  let p : SB.Perm :=
    { id := 0, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true }
  let player : SB.Pl := { life := life, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .hand, p := p }], pls := [player], fresh := 1, picks := fun _ => 1 }

/-- 607.2g: the amount actually chosen for payment belongs to the
new permanent's linked ability, under that printed pair only. -/
theorem entry_life_payment_links :
    let after := (moveWithLinkedLifePayment 0 0 2 3 0).run (entryPaymentExample 20)
    lifeV after 0 = 18 ∧ LinkedLoop.refsG 1 (.printed 3) after = [2] ∧
      LinkedLoop.refsG 1 (.printed 4) after = [] := by
  decide

example :
    let after := (moveWithLinkedLifePayment 0 0 2 3 0).run (entryPaymentExample 1)
    lifeV after 0 = 1 ∧ LinkedLoop.refsG 1 (.printed 3) after = [] ∧
      (findBf after 1).isSome = true := by
  decide

theorem ineligible_simultaneous_life_unchanged (source : Nat) (payments : List (Nat × Nat))
    (g : Game) (illegal : simultaneousLifeLegal g source payments = false) :
    (paySimultaneousLife source payments).run g = g := by
  unfold paySimultaneousLife
  rw [apply_life_deltas_run]
  simp [illegal, runPrims]

private def sharedLifeExample : Game :=
  let player (life : Int) : SB.Pl := { life := life, poison := 0, drewEmpty := false, lost := false }
  { objs := []
    pls := [player 20, player 0, player 30, player 0]
    team := some (fun seat => seat / 2)
    tshare := true
    picks := fun choice => if choice == (2, 11) then 3 else 0 }

example : ((setEachLifeTotal 0 11 (fun g => lifeV g 0)).run sharedLifeExample).evs =
    [.lifeChg 3 (-10)] := by decide

example : redistributionLegal sharedLifeExample [(0, 20), (1, 20)] = false := by decide

example :
    let g := (redistributeLife 0 [(0, 30), (3, 20)]).run sharedLifeExample
    (lifeV g 0, lifeV g 3) = (30, 20) := by decide

example : simultaneousLifeLegal sharedLifeExample 0 [(0, 12), (1, 9)] = false := by decide

example :
    ((paySimultaneousLife 0 [(0, 12), (1, 8)]).run sharedLifeExample).evs =
      [.lifeChg 0 (-12), .lifeChg 1 (-8)] := by decide

private def sharedLifeExchangeExample (pattern seat : Int) : Game :=
  { sharedLifeExample with ext := fun tag => if tag = ReplGame.rTag then
    [[-1, 0, pattern, seat, -1, -1, 11, 0, 0, -1, 0]] else [] }

example :
    let g := (exchangeLifeTotals 0 1 3).run (sharedLifeExchangeExample 3 0)
    (lifeV g 1, lifeV g 3, g.evs) = (20, 30, []) := by decide

example :
    let g := (exchangeLifeTotals 0 1 3).run (sharedLifeExchangeExample 4 2)
    (lifeV g 1, lifeV g 3, g.evs) = (20, 30, []) := by decide

example :
    let g := (exchangeLifeTotals 0 1 3).run sharedLifeExample
    (lifeV g 1, lifeV g 3, g.evs) = (30, 20, [.lifeChg 1 10, .lifeChg 3 (-10)]) := by decide

example :
    let before := { sharedLifeExample with ext := fun tag => if tag = ReplGame.rTag then
      [[-1, 0, 3, 1, -1, -1, 4, 2, 0, -1, 0]] else [] }
    let g := (ReplGame.replT (exchangeLifeTotals 0 1 3)).run before
    (lifeV g 1, lifeV g 3, g.evs) = (40, 20, [.lifeChg 1 20, .lifeChg 3 (-10)]) := by decide

end CR.LifeG

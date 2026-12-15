import CR.GameTap
import CR.Casting
import CR.GameCast
import CR.Replace
import CR.GameMoveR
/-!
# Commander (903): tax 903.8, commander damage 903.10a / 704.6c

* 903.8  casting a commander from the command zone costs {2} more for each previous cast
         from the command zone this game (an increase, 601.2f via totalCost)
* 903.10a/704.6c a player dealt 21+ COMBAT damage by the same commander over the game loses
         (a state-based action; tracked per (player, commander) — not per object, since the
         commander keeps its identity across zone changes for this rule: 903.3)
-/
namespace CR.Cmd
open CR CR.Gm

/-- casts from the command zone so far, per commander card -/
def tax (casts : Nat) : Nat := 2 * casts

def cmdCost (base : Cost) (casts incr reduce : Nat) : Cost := totalCost base (incr + tax casts) reduce

/-- combat damage ledger: (player, commander card) -> total -/
structure Ledger where
  dealt : Nat → Nat → Nat := fun _ _ => 0

def record (L : Ledger) (pl cmd n : Nat) (combat : Bool) : Ledger :=
  if combat then { dealt := fun p c => if p = pl ∧ c = cmd then L.dealt p c + n else L.dealt p c } else L

def cmdLoses (L : Ledger) (cmds : List Nat) (pl : Nat) : Bool := cmds.any fun c => decide (21 ≤ L.dealt pl c)

/-! ## Theorems -/

/-- the first cast from the command zone pays no tax; each later one pays {2} more. -/
theorem tax_first : tax 0 = 0 := rfl
theorem tax_step (k : Nat) : tax (k + 1) = tax k + 2 := by simp [tax]; omega

/-- 903.10a: only combat damage counts. -/
theorem noncombat_ignored (L : Ledger) (pl cmd n : Nat) : record L pl cmd n false = L := rfl

/-- the ledger only grows: once a player has lost to commander damage, more damage keeps it so. -/
theorem record_mono (L : Ledger) (pl cmd n : Nat) (b : Bool) (p c : Nat) :
    L.dealt p c ≤ (record L pl cmd n b).dealt p c := by
  unfold record; split
  · simp only; split <;> omega
  · exact Nat.le_refl _

theorem loses_stays (L : Ledger) (cmds : List Nat) (pl q cmd n : Nat) (b : Bool)
    (h : cmdLoses L cmds pl = true) : cmdLoses (record L q cmd n b) cmds pl = true := by
  simp only [cmdLoses, List.any_eq_true, decide_eq_true_eq] at *
  obtain ⟨c, hc, h21⟩ := h
  exact ⟨c, hc, Nat.le_trans h21 (record_mono L q cmd n b pl c)⟩

/-- damage from different commanders is NOT added together (20 + 20 from two commanders: alive). -/
theorem separate_commanders (L : Ledger) (cmds : List Nat) (pl : Nat)
    (h : ∀ c ∈ cmds, L.dealt pl c < 21) : cmdLoses L cmds pl = false := by
  simp only [cmdLoses, List.any_eq_false, decide_eq_true_eq]; intro c hc; have := h c hc; omega

/-! ## 903.9 commander to the command zone -/

/-- 903.9b: replacement "hand or library -> command zone instead", owner's choice `opt`.
Not limited by 614.5: it is applied directly to the destination, so applying it again
on the same event gives the same answer (idempotent), which is what "may apply more than
once" needs. -/
def cmdDest (isCmd : Bool) (opt : Bool) (to : Zone) : Zone :=
  if isCmd && opt && (to == .hand || to == .library) then .command else to

theorem cmdDest_idem (isCmd opt : Bool) (to : Zone) :
    cmdDest isCmd opt (cmdDest isCmd opt to) = cmdDest isCmd opt to := by
  unfold cmdDest; cases isCmd <;> cases opt <;> cases to <;> rfl

theorem cmdDest_other (opt : Bool) (to : Zone) : cmdDest false opt to = to := by simp [cmdDest]

/-- graveyard/exile/battlefield moves are NOT replaced (those use 903.9a instead). -/
theorem cmdDest_gy (isCmd opt : Bool) : cmdDest isCmd opt .graveyard = .graveyard ∧
    cmdDest isCmd opt .exile = .exile := by
  unfold cmdDest; cases isCmd <;> cases opt <;> simp

/-- 903.9a: SBA option — a commander put into graveyard/exile since the last check may go
to the command zone. Modelled on its zone event: eligible iff the event moved it there. -/
def sbaReturnOK (isCmd : Bool) (e : Event) : Bool :=
  match e with
  | .zone _ _ _ to => isCmd && (to == .graveyard || to == .exile)
  | _ => false

theorem sbaReturn_only_gy_exile (e : Event) (old n : Nat) (fr to : Zone) (he : e = .zone old n fr to)
    (h : sbaReturnOK true e = true) : to = .graveyard ∨ to = .exile := by
  subst he; simp [sbaReturnOK] at h; exact h

/-! ## Commander references (903.3d) -/

private def designatedCard (o : GO) : Bool :=
  o.cmdr.isSome && !o.token && !o.copy

/-- An independently represented commander card in the specified zone. -/
def commanderCardIn (z : Zone) (o : GO) : Bool :=
  o.zone == z && o.partOf.isNone && designatedCard o

/-- A permanent can be a commander through one of the cards merged into it. -/
def commanderPermanent (g : Game) (o : GO) : Bool :=
  onBf o && (designatedCard o || g.objs.any (fun part =>
    part.zone == .phased && part.partOf == some o.p.id && designatedCard part))

def controlsCommander (g : Game) (player : Nat) : Bool :=
  g.objs.any (fun o => commanderPermanent g o && ctlLive g o == player)

/-- Read the spell identity from the cast event. Copies and cards in other zones do not qualify. -/
def castCommander (v : GV) (player : Nat) : Event → Bool
  | .cast spell _ caster =>
    caster == player && v.objs.any (fun o => o.p.id == spell && commanderCardIn .stack o)
  | _ => false

theorem controlsCommander_spec (g : Game) (player : Nat) :
    controlsCommander g player = true ↔ ∃ o ∈ g.objs,
      commanderPermanent g o = true ∧ ctlLive g o = player := by
  simp [controlsCommander, List.any_eq_true]

theorem castCommander_spec (v : GV) (player spell name caster : Nat) :
    castCommander v player (.cast spell name caster) = true ↔
      caster = player ∧ ∃ o ∈ v.objs, o.p.id = spell ∧ commanderCardIn .stack o = true := by
  simp [castCommander, List.any_eq_true]

theorem commanderCardIn_spec (z : Zone) (o : GO) :
    commanderCardIn z o = true ↔
      o.zone = z ∧ o.partOf = none ∧ o.cmdr.isSome = true ∧ o.token = false ∧ o.copy = false := by
  simp [commanderCardIn, designatedCard, and_assoc]

/-- 903.3e: look up a player's commander objects by ownership in every game
zone, including hidden zones. A merged permanent represents its components. -/
def yourCommanders (g : Game) (player : Nat) : List GO :=
  g.objs.filter (fun o => o.owner == player && o.zone != .outside && o.zone != .phased &&
    (commanderCardIn o.zone o || commanderPermanent g o))

/-- Read from the current game using the relevant characteristic accessor. -/
def yourCommanderValues (read : Game → GO → α) (g : Game) (player : Nat) : List α :=
  (yourCommanders g player).map (read g)

theorem yourCommanderValues_contains (read : Game → GO → α) (g : Game)
    (player : Nat) (o : GO) (present : o ∈ g.objs) (owner : o.owner = player)
    (inGame : o.zone ≠ .outside) (inZone : o.zone ≠ .phased)
    (designated : commanderCardIn o.zone o = true) :
    read g o ∈ yourCommanderValues read g player := by
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨present, by simp [owner, inGame, inZone, designated]⟩

/-- Current characteristics supported by the unified continuous-effect reader. -/
def yourCommanderLayers (g : Game) (player : Nat) : List UNow.CV :=
  yourCommanderValues (fun g o => UNow.uNow g.tbase g o o.p.id) g player

/-! ## 903.8 casting from the command zone on the game -/
def findIn (g : Game) (z : Zone) (pl i : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == i && o.zone == z && holderOf o == pl

/-- any zone -> stack as a new object; the zone event names the zone it came from -/
def toStackFrom (g : Game) (o : GO) : Game := stackMove g o o.zone

structure CC where
  c     : CR.Gm.CS
  casts : Nat → Nat := fun _ => 0     -- per commander card (name id): casts from command zone

def findCmd (g : Game) (pl i : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == i && o.zone == .command && holderOf o == pl

def castCmd (cost : Nat → Cost) (sorc : Nat → Bool) (mainPhase : Bool) (x : CC) (pl i : Nat) : CC :=
  if seatAllowed x.c.ps.s.g x.c.ps.holder pl = false then x else
  match findCmd x.c.ps.s.g pl i with
  | none => x
  | some o =>
    if !mayCast (sorc o.p.name) mainPhase (seatAllowed x.c.ps.s.g x.c.ps.active pl) x.c.ps.s.stack.isEmpty then x else
    match payS x.c pl (cmdCost (cost o.p.name) (x.casts o.p.name) 0 0) with
    | none => x
    | some p' =>
      let s0 := x.c.ps.s
      let s1 : WG := { s0 with g := recordCastColors s0.g (castPaymentColors s0.g (x.c.pools.getD pl {}) p') (toStackFrom s0.g o), stack := (s0.g.fresh, 0) :: s0.stack }
      { c := { ps := { x.c.ps with s := s1, passes := 0 },
               pools := x.c.pools.set pl p', snow := snowAfter x.c pl (cmdCost (cost o.p.name) (x.casts o.p.name) 0 0).snowS },
        casts := fun n => if n = o.p.name then x.casts n + 1 else x.casts n }

/-- 117.1a: needs priority -/
theorem castCmd_priority (cost sorc m) (x : CC) (pl i : Nat) (h : seatAllowed x.c.ps.s.g x.c.ps.holder pl = false) :
    castCmd cost sorc m x pl i = x := by unfold castCmd; rw [if_pos h]

/-- 727: can't pay the taxed cost -> nothing happens, tax count unchanged -/
theorem castCmd_unpaid (cost sorc m) (x : CC) (pl i : Nat) (o : GO) (hf : findCmd x.c.ps.s.g pl i = some o)
    (hp : payS x.c pl (cmdCost (cost o.p.name) (x.casts o.p.name) 0 0) = none) :
    castCmd cost sorc m x pl i = x := by
  unfold castCmd; split
  · rfl
  · rw [hf]; simp only; split
    · rfl
    · rw [hp]

/-- every cast either changes nothing or raises exactly that commander's count by one -/
theorem castCmd_counts (cost sorc m) (x : CC) (pl i : Nat) :
    castCmd cost sorc m x pl i = x ∨
    ∃ o, findCmd x.c.ps.s.g pl i = some o ∧ (castCmd cost sorc m x pl i).casts o.p.name = x.casts o.p.name + 1 := by
  unfold castCmd; split
  · exact Or.inl rfl
  · cases hf : findCmd x.c.ps.s.g pl i with
    | none => exact Or.inl rfl
    | some o =>
      simp only; split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · exact Or.inr ⟨o, rfl, by simp⟩

/-- the generic part of the cost is base + {2} per earlier cast (no other changes) -/
theorem cmdCost_generic (base : Cost) (k : Nat) : (cmdCost base k 0 0).generic = base.generic + 2 * k := by
  simp [cmdCost, totalCost, tax]

/-! ## 903.9b joined to zone moves (GameMoveR): applied after the 616 loop, any number of times -/

def moveRC (pick : List (Rep Mv) → Mv → Nat) (rs : List (Rep Mv)) (isCmd : Nat → Bool) (opt : Bool)
    (g : Game) (m : Mv) : Game :=
  match (replace pick rs m).1 with
  | none => g
  | some m' => moveBf g m'.t (cmdDest (isCmd m'.t) opt m'.to)

/-- non-commanders move exactly as in GameMoveR -/
theorem moveRC_plain (pick rs) (g : Game) (m : Mv) (opt : Bool) :
    moveRC pick rs (fun _ => false) opt g m = moveR pick rs g m := by
  unfold moveRC moveR; cases h : (replace pick rs m).1 <;> simp [cmdDest]

/-- 903.9b: if the owner opts in, a commander never ends up in hand or library -/
theorem moveRC_never_hand (pick rs) (isCmd : Nat → Bool) (g : Game) (m m' : Mv)
    (h : (replace pick rs m).1 = some m') (hc : isCmd m'.t = true) (hh : m'.to = .hand ∨ m'.to = .library) :
    moveRC pick rs isCmd true g m = moveBf g m'.t .command := by
  unfold moveRC; rw [h]; simp only [cmdDest, hc]; rcases hh with hh | hh <;> simp [hh]

end CR.Cmd

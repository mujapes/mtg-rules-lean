import CR.CtrActs
import CR.ReplGame
/-!
# 701.54 the Ring tempts you
* 54c first time: get The Ring emblem; each temptation raises the level (abilities unlock at
  2,3,4 temptations; more than 4 adds nothing new)
* 54a choose a creature you control (if any) as Ring-bearer; replaces the old one
* 54a/b bearer ends when another player gains control; not copiable
* 54d "whenever the Ring tempts you" triggers even if no creature could be chosen
-/
namespace CR.Ring

structure St where
  level : Nat := 0            -- times tempted (0 = no emblem)
  bearer : Option Nat := none

def tempt (yours : List Nat) (choice : Option Nat) (s : St) : St :=
  { level := s.level + 1,
    bearer := match choice with
      | some c => if yours.contains c then some c else s.bearer.filter yours.contains
      | none => s.bearer.filter yours.contains }

/-- number of Ring abilities active: min level 4 -/
def abilities (s : St) : Nat := min s.level 4

theorem tempt_counts (y : List Nat) (c : Option Nat) (s : St) : (tempt y c s).level = s.level + 1 := rfl

theorem new_bearer (y : List Nat) (c : Nat) (s : St) (h : y.contains c = true) : (tempt y (some c) s).bearer = some c := by
  simp only [tempt, h, if_true]

theorem filt (p : Nat → Bool) (o : Option Nat) (b : Nat) (h : o.filter p = some b) : p b = true := by
  cases o with
  | none => simp [Option.filter] at h
  | some a => simp only [Option.filter] at h; split at h <;> simp_all

/-- the bearer is always one of your creatures -/
theorem bearer_yours (y : List Nat) (c : Option Nat) (s : St) (b : Nat) (h : (tempt y c s).bearer = some b) :
    y.contains b = true := by
  cases c with
  | none => exact filt _ _ _ h
  | some a =>
    simp only [tempt] at h
    by_cases ha : y.contains a = true
    · rw [if_pos ha] at h; injection h with h; subst h; exact ha
    · rw [if_neg ha] at h; exact filt _ _ _ h

theorem abilities_cap (y : List Nat) (c : Option Nat) (s : St) (h : 4 ≤ s.level) :
    abilities (tempt y c s) = abilities s := by simp [abilities, tempt]; omega

/-- control change: lose bearer status (54a) -/
def lostControl (s : St) (x : Nat) : St := { s with bearer := s.bearer.filter (· != x) }
theorem lost_clears (s : St) (x : Nat) : (lostControl s x).bearer ≠ some x := by
  simp [lostControl, Option.filter]; split <;> simp_all
end CR.Ring

namespace CR.Ring
open CR CR.Gm CR.GameValid

def ringEmblem (name player : Nat) (o : GO) : Bool :=
  o.emblem && o.zone == .command && o.owner == player && o.p.name == name

private def nameEmblem (name player id : Nat) (o : GO) : GO :=
  if o.p.id == id && o.emblem && o.zone == .command && o.owner == player then
    { o with p := { o.p with name := name } }
  else o

private theorem nameEmblem_kept (name player id : Nat) : Kept (nameEmblem name player id) := by
  intro o
  unfold nameEmblem
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first temptation creates the player's named emblem before choosing
a creature. Later temptations reuse that emblem. -/
def ensureEmblem (name player : Nat) : EffI :=
  .look (fun g => if g.objs.any (ringEmblem name player) then 1 else 0) fun existing =>
    if existing = 1 then .prims 0 []
    else .bind (.emblem player) fun id =>
      .gen (fun _ => nameEmblem name player id) (fun g => g) (fun _ => nameEmblem_kept name player id)
        (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem ensureEmblem_reuse (name player : Nat) (g : Game)
    (existing : g.objs.any (ringEmblem name player) = true) :
    (ensureEmblem name player).run g = g := by
  simp only [ensureEmblem, EffI.run, existing, ite_true, runPrims, List.foldl_nil]

theorem ensureEmblem_creates (name player : Nat) (g : Game)
    (missing : g.objs.any (ringEmblem name player) = false) :
    ∃ o ∈ ((ensureEmblem name player).run g).objs, o.p.id = g.fresh ∧ ringEmblem name player o = true := by
  simp only [ensureEmblem, EffI.run, missing, Bool.false_eq_true, ite_false, genRun, emblemG]
  refine ⟨nameEmblem name player g.fresh (emblemNew player g.fresh),
    List.mem_map_of_mem (List.mem_append_right _ (by simp)), ?_, ?_⟩
  · simp [nameEmblem, emblemNew]
  · simp [nameEmblem, emblemNew, ringEmblem]

theorem ensureEmblem_events (name player : Nat) (g : Game) :
    ((ensureEmblem name player).run g).evs = g.evs := by
  unfold ensureEmblem
  cases h : g.objs.any (ringEmblem name player) <;>
    simp [EffI.run, h, runPrims, genRun, emblemG]

/-- The signed second event payload is the chosen creature's ID, or -1
when there was no creature to choose. -/
def temptationEvent (player : Nat) (choice : Option Nat) : Event :=
  .ext 54 [(player : Int), (choice.map Int.ofNat).getD (-1)]

def temptedPlayer : Event → Option Nat
  | .ext 54 [player, _] => if player < 0 then none else some player.toNat
  | _ => none

def temptationCount (events : List Event) (player : Nat) : Nat :=
  (events.filter (fun e => temptedPlayer e == some player)).length

def ringAbilityCount (g : Game) (player : Nat) : Nat := min (temptationCount g.evs player) 4

private def bearerChange (player id : Nat) (g : Game) (o : GO) : GO :=
  if onBf o && ctlLive g o == player then
    { o with p := desF .ringBearer (o.p.id == id) o.p }
  else o

private theorem bearerChange_kept (player id : Nat) (g : Game) : Kept (bearerChange player id g) := by
  intro o
  unfold bearerChange
  split
  · simp
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def ringChoice (g : Game) (player key : Nat) : Option Nat :=
  let candidates := (CtrA.bolsterCreatures g player).map (·.p.id)
  let chosen := g.picks (player, key)
  if candidates.contains chosen then some chosen else candidates.head?

private def logTemptation (player : Nat) (chosen : Option Nat) (g : Game) : Game :=
  { g with evs := g.evs ++ [temptationEvent player chosen] }

private theorem logTemptation_book (player : Nat) (chosen : Option Nat) :
    BookOnly (logTemptation player chosen) :=
  fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def chooseRingBearer (player key : Nat) : EffI :=
  ReplGame.lookL (fun g => (ringChoice g player key).toList) fun
    | id :: _ => .gen (bearerChange player id) (logTemptation player (some id))
        (bearerChange_kept player id) (logTemptation_book player (some id))
    | [] => .book (logTemptation player none) (logTemptation_book player none)

/-- Resolve the temptation and emit its event even if no creature was eligible.
Only a real selection changes the player's existing designation. -/
def temptRing (name player key : Nat) : EffI :=
  .seq (ensureEmblem name player) (chooseRingBearer player key)

theorem temptation_logged (name player key : Nat) (g : Game) :
    let prepared := (ensureEmblem name player).run g
    ((temptRing name player key).run g).evs =
      prepared.evs ++ [temptationEvent player (ringChoice prepared player key)] := by
  simp only [temptRing, EffI.run, chooseRingBearer, ReplGame.lookL_run]
  cases ringChoice ((ensureEmblem name player).run g) player key <;> rfl

theorem temptation_increases (events : List Event) (player : Nat) (choice : Option Nat) :
    temptationCount (events ++ [temptationEvent player choice]) player = temptationCount events player + 1 := by
  simp [temptationCount, temptationEvent, temptedPlayer, List.filter_append]

theorem temptRing_increases (name player key : Nat) (g : Game) :
    temptationCount ((temptRing name player key).run g).evs player = temptationCount g.evs player + 1 := by
  rw [temptation_logged, temptation_increases, ensureEmblem_events]

/-- A printed “whenever the Ring tempts you” ability listens to the
completed temptation event for its controller. -/
def temptationPat : GPat := fun source event => temptedPlayer event == some source.p.ctrl

theorem temptationPat_player (source : GO) (player : Nat) (choice : Option Nat) :
    temptationPat source (temptationEvent player choice) = true ↔ source.p.ctrl = player := by
  simp [temptationPat, temptationEvent, temptedPlayer, @eq_comm Nat player source.p.ctrl]

end CR.Ring

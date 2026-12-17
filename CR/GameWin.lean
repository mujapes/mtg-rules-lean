import CR.GameTrig
import CR.SubtypeType
import CR.TrigMulti
import CR.SectorState
/-!
# 117.5 window on the combined game: SBAs to fixpoint, then triggers to the stack (APNAP)

`WG` = game + waiting triggered abilities + the stack. Each SBA round adds the abilities
that its own zone events triggered (GameTrig.collect, look-back per 603.10a).
Instantiates Window.WinSys, so `window_ready` holds for the real game: after the window
no SBA applies and no triggered ability is left waiting — for all states and all cards.
-/
namespace CR.Gm
open CR.SB

/-- 613 inside the window: recompute power and toughness of every object by a rule `pt` that
reads the game (layers, static abilities, CDAs); nothing else changes -/
def upd (pt : Game → GO → Nat × Int) (g : Game) (o : GO) : GO :=
  { o with p := { o.p with power := (pt g o).1, tough := (pt g o).2 } }

def setPT (pt : Game → GO → Nat × Int) (g : Game) : Game := { g with objs := g.objs.map (upd pt g) }

/-- no layers: P/T as stored -/
def ptNone : Game → GO → Nat × Int := fun _ o => (o.p.power, o.p.tough)

theorem upd_none (g : Game) (o : GO) : upd ptNone g o = o := by
  cases o with | mk z t c ow p dz => cases p; rfl

theorem setPT_none (g : Game) : setPT ptNone g = g := by
  cases g with | mk objs => simp only [setPT]; congr 1; exact (List.map_congr_left (fun o _ => upd_none _ o)).trans (List.map_id objs)

theorem μ_setPT (pt) (g : Game) : μ (setPT pt g) = μ g := by
  unfold μ M setPT; simp only [List.map_map]; rfl

theorem mem_setPT (pt) (g : Game) (o : GO) (h : o ∈ (setPT pt g).objs) : ∃ x ∈ g.objs, o = upd pt g x := by
  simp only [setPT, List.mem_map] at h; obtain ⟨x, hx, e⟩ := h; exact ⟨x, hx, e.symm⟩

theorem upd_mem (pt) (g : Game) (x : GO) (h : x ∈ g.objs) : upd pt g x ∈ (setPT pt g).objs :=
  List.mem_map_of_mem h

/-- 208.3/301.7a: the default P/T rule: creatures keep their stored P/T, other objects (a Vehicle
that isn't crewed, any noncreature) have none (0/0) -/
def ptCre : Game → GO → Nat × Int := fun _ o =>
  if o.p.creatureOrBattle && !o.p.siege then (o.p.power, o.p.tough) else (0, 0)

theorem ptCre_idem (g : Game) : setPT ptCre (setPT ptCre g) = setPT ptCre g := by
  simp only [setPT, List.map_map]; congr 1
  apply List.map_congr_left; intro o _
  simp only [Function.comp, upd, ptCre]
  split <;> simp_all

/-! ## 613.1d layer 4: type-changing effects (types, creature bit, subtypes; 205.3d clean) -/

def updT (typeOf : Nat → Option Nat) (ty : Game → GO → TyV) (g : Game) (o : GO) : GO :=
  -- Keep the stored card kind for special actions that reveal a face-down command card.
  let value : TyV := if blankCommandCard g o then ⟨o.p.ctype, o.p.creatureOrBattle, o.p.subs⟩ else ty g o
  let q : Perm := { o.p with ctype := value.ctype, creatureOrBattle := value.cre, subs := value.subs }
  { o with p := SubtypeType.clean typeOf q }

def setTY (typeOf : Nat → Option Nat) (ty : Game → GO → TyV) (g : Game) : Game :=
  { g with objs := g.objs.map (updT typeOf ty g) }

theorem mem_setTY (tf ty) (g : Game) (o : GO) (h : o ∈ (setTY tf ty g).objs) : ∃ x ∈ g.objs, o = updT tf ty g x := by
  simp only [setTY, List.mem_map] at h; obtain ⟨x, hx, e⟩ := h; exact ⟨x, hx, e.symm⟩

theorem updT_mem (tf ty) (g : Game) (x : GO) (h : x ∈ g.objs) : updT tf ty g x ∈ (setTY tf ty g).objs :=
  List.mem_map_of_mem h

/-- no type-changing effects: types as stored -/
def tyNone : Game → GO → TyV := fun _ o => ⟨o.p.ctype, o.p.creatureOrBattle, o.p.subs⟩

/-- layer 4 never changes the window's termination measure (only counters, attachment, zones and
ceasing count) -/
theorem μ_setTY (typeOf ty) (g : Game) : μ (setTY typeOf ty g) = μ g := by
  unfold μ M setTY; simp only [List.map_map]
  congr 2

/-- with no effects and legal subtypes, layer 4 changes nothing -/
theorem updT_none (typeOf) (g : Game) (o : GO) (h : SubtypeType.subsOK typeOf o.p = true) :
    updT typeOf tyNone g o = o := by
  have := SubtypeType.clean_id typeOf o.p h
  cases o with | mk z t c ow p dz => cases p; simp only [updT, tyNone, ite_self] at this ⊢; rw [this]

/-- THEOREM (205.3d in the window): after layer 4 every object's subtypes match its types -/
theorem setTY_subsOK (typeOf ty) (g : Game) (o : GO) (h : o ∈ (setTY typeOf ty g).objs) :
    SubtypeType.subsOK typeOf o.p = true := by
  simp only [setTY, List.mem_map] at h
  obtain ⟨x, _, rfl⟩ := h
  exact SubtypeType.clean_ok typeOf _

/-- layer 4 keeps every object's id, zone, controller and owner -/
theorem updT_keeps (typeOf ty) (g : Game) (o : GO) :
    (updT typeOf ty g o).zone = o.zone ∧ (updT typeOf ty g o).p.id = o.p.id ∧
    (updT typeOf ty g o).p.ctrl = o.p.ctrl ∧ (updT typeOf ty g o).owner = o.owner := by
  simp [updT, SubtypeType.clean]

/-- 613: layers 4 then 7: types first, then power/toughness on the typed board -/
def lay (typeOf : Nat → Option Nat) (ty : Game → GO → TyV) (pt : Game → GO → Nat × Int) (g : Game) : Game :=
  setPT pt (setTY typeOf ty g)

/-- the object after layers 4+7 -/
def layo (typeOf : Nat → Option Nat) (ty : Game → GO → TyV) (pt : Game → GO → Nat × Int) (g : Game) (o : GO) : GO :=
  upd pt (setTY typeOf ty g) (updT typeOf ty g o)

/-- layer 4 reads no layer-7 result and is stable on its own output: after recomputation every
object's type rule gives what it gave before -/
def TyStable (typeOf : Nat → Option Nat) (ty : Game → GO → TyV) (pt : Game → GO → Nat × Int) : Prop :=
  ∀ g o, ty (lay typeOf ty pt g) (layo typeOf ty pt g o) = ty g o

theorem hasType_congr (a b : Perm) (h1 : a.ctype = b.ctype) (h2 : a.creatureOrBattle = b.creatureOrBattle)
    (h3 : a.pw = b.pw) (h4 : a.siege = b.siege) (h5 : a.battleNS = b.battleNS) : a.hasType = b.hasType := by
  funext t; simp only [Perm.hasType, Perm.isCreature, h1, h2, h3, h4, h5]

theorem updT_again (typeOf ty pt) (g g2 : Game) (o : GO) (h : ty g2 (layo typeOf ty pt g o) = ty g o)
    (same : blankCommandCard g2 (layo typeOf ty pt g o) = blankCommandCard g o) :
    updT typeOf ty g2 (layo typeOf ty pt g o) = layo typeOf ty pt g o := by
  cases blank : blankCommandCard g o with
  | true =>
    have last : blankCommandCard g2 (layo typeOf ty pt g o) = true := same.trans blank
    have cleaned : SubtypeType.subsOK typeOf (layo typeOf ty pt g o).p = true := by
      simpa [layo, upd, updT, blank, SubtypeType.subsOK, SubtypeType.fits, Perm.hasType, Perm.isCreature] using
        (SubtypeType.clean_ok typeOf o.p)
    simp [updT, last, SubtypeType.clean_id _ _ cleaned]
  | false =>
    have last : blankCommandCard g2 (layo typeOf ty pt g o) = false := same.trans blank
    have e := hasType_congr
      ({ (layo typeOf ty pt g o).p with ctype := (ty g o).ctype, creatureOrBattle := (ty g o).cre, subs := (ty g o).subs } : Perm)
      ({ o.p with ctype := (ty g o).ctype, creatureOrBattle := (ty g o).cre, subs := (ty g o).subs } : Perm)
      (by simp [layo, upd, updT, blank, SubtypeType.clean]) (by simp [layo, upd, updT, blank, SubtypeType.clean])
      (by simp [layo, upd, updT, blank, SubtypeType.clean]) (by simp [layo, upd, updT, blank, SubtypeType.clean]) (by simp [layo, upd, updT, blank, SubtypeType.clean])
    simp only [updT, last, Bool.false_eq_true, if_false, h, SubtypeType.clean, SubtypeType.fits_congr _ _ e]
    simp [layo, upd, updT, blank, SubtypeType.clean, List.filter_filter]

/-- THEOREM (613): with a stable type rule and an idempotent P/T rule, recomputing all layers
twice = once (what the 117.5 window needs) -/
theorem lay_idem (typeOf ty pt) (hS : TyStable typeOf ty pt)
    (hP : ∀ g, setPT pt (setPT pt g) = setPT pt g) (g : Game) :
    lay typeOf ty pt (lay typeOf ty pt g) = lay typeOf ty pt g := by
  have hT : setTY typeOf ty (lay typeOf ty pt g) = lay typeOf ty pt g := by
    have : (lay typeOf ty pt g).objs = g.objs.map (layo typeOf ty pt g) := by
      simp only [lay, setPT, setTY, List.map_map]; rfl
    show { lay typeOf ty pt g with objs := (lay typeOf ty pt g).objs.map (updT typeOf ty (lay typeOf ty pt g)) } = _
    rw [this, List.map_map]
    have e2 : g.objs.map (updT typeOf ty (lay typeOf ty pt g) ∘ layo typeOf ty pt g) = g.objs.map (layo typeOf ty pt g) :=
      List.map_congr_left (fun o _ => updT_again typeOf ty pt _ _ o (hS _ o) (by
        simp only [blankCommandCard]
        rw [show (layo typeOf ty pt g o).zone = o.zone from (updT_keeps typeOf ty g o).1,
          show (layo typeOf ty pt g o).p.id = o.p.id from (updT_keeps typeOf ty g o).2.1]
        rfl))
    rw [e2, ← this]
  unfold lay at hT ⊢; rw [hT]; exact hP _

/-- subtypes with no type constraint: the default for the loop -/
def anyT : Nat → Option Nat := fun _ => none

theorem clean_anyT (h : Perm) : SubtypeType.clean anyT h = h := by
  cases h; simp [SubtypeType.clean, anyT, SubtypeType.fits]

/-- THEOREM: the no-type-effects default is stable for ANY P/T rule, so a WG default can use it -/
theorem tyNone_stable (pt : Game → GO → Nat × Int) : TyStable anyT tyNone pt := by
  intro g o
  simp [tyNone, layo, upd, updT, clean_anyT]

/-- A spell copy keeps the source of its announced choices and the target
changes that were already in effect when the copy was made. -/
structure SpellCopyOrigin where
  original : Nat
  targetChanges : List (List Int)
  newTargets : Option (List Tgt) := none

/-- the window state carries the game's P/T rule (fixed for the game; default: no layers).
`ptIdem`: recomputing twice = once (613: characteristics come from base + effects) -/
structure WG where
  g     : Game
  pend  : List (Waiting (Nat × Nat)) := []
  stack : List (Nat × Nat) := []
  pt    : Game → GO → Nat × Int := ptCre
  ptIdem : ∀ g, setPT pt (setPT pt g) = setPT pt g := by exact ptCre_idem
  tyOf  : Nat → Option Nat := anyT          -- 205.3d: card type of each subtype (none: unconstrained)
  ty    : Game → GO → TyV := tyNone         -- 613.1d layer 4: types after type-changing effects
  tyS   : TyStable tyOf ty pt := by exact tyNone_stable _
  dels  : List DT := []   -- 603.7: delayed triggered abilities waiting for their event (each with its own uid)
  dfresh : Nat := 0       -- next delayed-trigger uid
  plog  : List (Waiting (Nat × Nat)) := []   -- 603.3d: every triggered ability put on the stack, in order
  ann   : Nat := 0        -- 603.3d/115.10: how many of plog have announced their targets
  etg   : List (Nat × (Nat × Nat) × List Tgt) := []   -- 113.7a/601.2c/603.3d: each ability entry's own record (entry id, stack key, chosen targets), newest first
  eControllers : List (Nat × Nat) := []  -- controller of each announced ability, keyed by its entry id
  eActivationX : List (Nat × Nat) := []  -- chosen X of each successfully activated entry
  eCrewMembers : List (Nat × List Nat) := [] -- creatures tapped for each successful crew activation
  eAbilityCopies : List Nat := [] -- stack entry ids created by copying an ability
  eCopiedCrewReferences : List (Nat × List Nat) := [] -- copied instructions read the original tapped creatures
  efresh : Nat := 0       -- next ability entry id
  tch   : List (Nat × Nat × List Tgt) := []   -- 603.3d: target choices for triggers about to be put (log index, chooser, targets)
  -- R33 core pass (a), GAPS 332: the Rules data the SBA-round trigger window needs, carried like pt/ty (reason for
  -- new WG fields: wstep/wsys take only abil; the loop's Rules reach the window through its state)
  wmore : Game → List (Waiting (Nat × Nat) → Nat) := fun _ => []   -- 603.2d: Rules.tmore
  wonce : (Nat × Nat) → Bool := fun _ => false                     -- 603.2h: Rules.tonce
  wmode : Game → (Nat × Nat) → Option Nat := fun _ _ => none       -- 603.3c: mode chosen for a modal trigger as it is put on the stack (none: not modal)
  spellCopies : List (Nat × SpellCopyOrigin) := []
  modalAnn : List (Nat × Nat) := []   -- 700.17: trigger log index and player for mode announcements
  modes : List (Waiting (Nat × Nat) × Nat) := []                   -- 603.3c: each modal trigger put on the stack with its mode, fixed then (append only)
  wlegal : Game → (Nat × Nat) → Bool := fun _ _ => true             -- 603.3c (R34): false = a modal trigger none of whose modes can be chosen on this board; no mode is chosen and it is removed (never put on the stack)
  wif : (Nat × Nat) → Game → Bool := fun _ _ => true                -- 603.4 (R36, GAPS 348): the intervening-if condition of triggered ability key, read on the game right after the trigger event; false = it does not trigger (fed from Rules.tif at the start, CR/WinDataFixed)

/-- 603.2h: the controller already took the action of once-each-turn ability ab this turn (= GameValidAllP1.tdoneG) -/
def wdone (g : Game) (c : Nat) (ab : Nat × Nat) : Bool := g.tdone.any (fun e => e.1 == g.cleanups && e.2.1 == c && e.2.2 == ab)

/-- R33: what an SBA round triggers, after 603.2h (once each turn) and 603.2d (extra triggers), as on the loop;
R36: and 603.4 (an intervening-if condition false on the board after the event: it does not trigger) -/
def wnew (s : WG) (g' : Game) (l : List (Waiting (Nat × Nat))) : List (Waiting (Nat × Nat)) :=
  (TrigMulti.more (s.wmore g') (TrigMulti.onceT s.wonce (wdone g') l)).filter fun w => s.wif w.ab g'

theorem wnew_sub (s : WG) (g' : Game) (l : List (Waiting (Nat × Nat))) (w) (h : w ∈ wnew s g' l) : w ∈ l :=
  (List.mem_filter.mp (TrigMulti.more_sub _ _ w (List.mem_filter.mp h).1)).1

/-- 800.4d: a player who left the game can no longer put a trigger
on the stack. An unset seat in an intermediate state has not left. -/
def waitingControllerPresent (g : Game) (player : Nat) : Bool :=
  !(g.pls[player]?).any (·.lost)

def waitingAccepted (s : WG) (g : Game) (w : Waiting (Nat × Nat)) : Bool :=
  waitingControllerPresent g w.ctrl && s.wlegal g w.ab

/-- 603.3c: the modes of the modal triggers about to be put on the stack, chosen on the board they are put from -/
def modeRec (s : WG) (g : Game) : List (Waiting (Nat × Nat) × Nat) :=
  (s.pend.filter (waitingAccepted s g)).filterMap fun w => (s.wmode g w.ab).map fun m => (w, m)

def dilemmaTag : Nat := 131

/-- The index is in the public trigger log, after removing entries that
have no legal mode. Each accepted trigger contributes at most one choice. -/
def modalAnnouncements (s : WG) (g : Game) : List (Nat × Nat) :=
  ((s.pend.filter (waitingAccepted s g)).zipIdx s.plog.length).filterMap fun (w, index) =>
    if (s.wmode g w.ab).isSome then some (index, w.ctrl) else none

def triggerDilemmaEvents (s : WG) : List Event :=
  s.modalAnn.filterMap fun (index, player) =>
    if s.ann ≤ index then some (.ext dilemmaTag [(player : Int), (index : Int)]) else none

theorem triggerDilemma_keeps_holders (s : WG) (e : Event)
    (recorded : e ∈ triggerDilemmaEvents s) (id : Int) : StickerTrace.followMove id e = id := by
  obtain ⟨⟨index, player⟩, _, found⟩ := List.mem_filterMap.mp recorded
  change (if s.ann ≤ index then some (.ext dilemmaTag [(player : Int), (index : Int)]) else none) =
    some e at found
  by_cases fresh : s.ann ≤ index
  · simp [fresh] at found
    subst e
    rfl
  · simp [fresh] at found

end CR.Gm

namespace CR.GameValidAll
open CR.Gm

def stateTriggerTag : Nat := 159

/-- A registered table row ignores ordinary events and evaluates its
condition only at the state-trigger check. -/
def stateTriggerRow (condition : GV → List (Nat × Nat)) : GV → Event → List (Nat × Nat) :=
  fun view event => if event == .ext stateTriggerTag [] then condition view else []

def registerStateTriggerRows (g : Game) (rows : List Nat) : Game :=
  { g with ext := fun tag => if tag = stateTriggerTag then rows.map (fun (row : Nat) => [Int.ofNat row]) else g.ext tag }

/-- The current board is tested only for table rows registered as
state triggers. An entry already on the stack or waiting blocks itself. -/
def stateTriggerWaits (s : WG) (g : Game) : List (Waiting (Nat × Nat)) :=
  let possible := (gtFires g (.ext stateTriggerTag [])).filter fun w =>
    (g.ext stateTriggerTag).contains [(ktJ w.ab : Int)] &&
      !s.stack.contains w.ab && !(s.pend.any (fun waiting => waiting.ab == w.ab)) &&
      s.wif w.ab g
  ((possible.map (fun w => (w.ctrl, w.ab))).eraseDups).map (fun (ctrl, ab) => ⟨ctrl, ab⟩)

theorem stateTriggerWaits_member (s : WG) (g : Game) (w : Waiting (Nat × Nat))
    (present : w ∈ stateTriggerWaits s g) :
    w ∈ gtFires g (.ext stateTriggerTag []) ∧
      s.stack.contains w.ab = false ∧ (s.pend.any (fun waiting => waiting.ab == w.ab)) = false := by
  unfold stateTriggerWaits at present
  obtain ⟨⟨ctrl, ab⟩, row, rfl⟩ := List.mem_map.mp present
  obtain ⟨w, eligible, eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp row)
  cases w
  cases eq
  have conditions := (List.mem_filter.mp eligible).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at conditions
  exact ⟨(List.mem_filter.mp eligible).1, conditions.1.1.2, conditions.1.2⟩

end CR.GameValidAll

namespace CR.Gm
open CR.GameValidAll CR.SB

/-- Append the state triggers after the event triggers of this round.
The state test uses the board after the state-based action. -/
def sbaWaiting (s : WG) (g : Game) (eventTriggerWaits : List (Waiting (Nat × Nat))) :
    List (Waiting (Nat × Nat)) :=
  eventTriggerWaits ++ stateTriggerWaits { s with pend := s.pend ++ eventTriggerWaits } g

/-- one SBA round, collecting what it triggered (603.2/603.3), after 603.2h/603.2d (R33) -/
def wstep (abil : GO → List GPat) (s : WG) : WG :=
  if applies s.g then
    let g' := step s.g
    let new := (run (bfView s.g) s.g.fresh s.g.objs).2.1 ++ lostEvs s.g ++ unattEvs s.g   -- R27: 603.10f "loses the game" triggers; R30: 603.10c unattached
    { s with g := g', pend := s.pend ++ sbaWaiting s g' (wnew s g' (collect abil s.g g' new)) }
  else s

theorem wstep_state_trigger (abil : GO → List GPat) (s : WG)
    (w : Waiting (Nat × Nat)) (applied : applies s.g = true)
    (ready : let g := step s.g
      let events := (run (bfView s.g) s.g.fresh s.g.objs).2.1 ++ lostEvs s.g ++ unattEvs s.g
      let pending := s.pend ++ wnew s g (collect abil s.g g events)
      w ∈ stateTriggerWaits { s with pend := pending } g) :
    w ∈ (wstep abil s).pend := by
  unfold wstep
  rw [if_pos applied]
  exact List.mem_append_right _ (List.mem_append_right _ ready)

/-- one SBA round on the recomputed board (613 before 704.3), collecting what it triggered;
idle when nothing applies -/
def wstepL (abil : GO → List GPat) (s : WG) : WG :=
  if applies (lay s.tyOf s.ty s.pt s.g) then wstep abil { s with g := lay s.tyOf s.ty s.pt s.g } else s

/-- 603.3b: the controllers' chosen order of the waiting abilities (stable, so APNAP grouping
afterwards keeps each player's choice) -/
def chosen (g : Game) (ws : List (Waiting (Nat × Nat))) : List (Waiting (Nat × Nat)) :=
  ws.mergeSort fun a b => decide (g.tord a.ab ≤ g.tord b.ab)

theorem chosen_eq_nil (g : Game) (ws : List (Waiting (Nat × Nat))) (h : chosen g ws = []) : ws = [] := by
  have := congrArg List.length h
  simpa [chosen, List.length_mergeSort] using this

/-- 603.3b: nothing lost or invented by the players' ordering -/
theorem chosen_perm (g : Game) (ws : List (Waiting (Nat × Nat))) : (chosen g ws).Perm ws :=
  List.mergeSort_perm _ _

/-- 603.3b: the waiting abilities go to the APNAP step in the order their controllers chose -/
theorem chosen_sorted (g : Game) (ws : List (Waiting (Nat × Nat))) :
    (chosen g ws).Pairwise fun a b => g.tord a.ab ≤ g.tord b.ab := by
  have h := List.pairwise_mergeSort (le := fun (a b : Waiting (Nat × Nat)) => decide (g.tord a.ab ≤ g.tord b.ab))
    (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) ws
  exact h.imp (fun hab => by simpa using hab)

/-- with no choice made (all ranks equal) the order they triggered in is kept -/
theorem chosen_default (g : Game) (ws : List (Waiting (Nat × Nat))) (h : ∀ k, g.tord k = 0) :
    chosen g ws = ws := by
  unfold chosen
  apply List.mergeSort_of_pairwise
  induction ws with
  | nil => exact List.Pairwise.nil
  | cons w t ih => exact List.Pairwise.cons (fun _ _ => by simp [h]) ih

/-- 805.7: each team uses the rank of its first seat in APNAP order. -/
def triggerOrderKey (g : Game) (n active seat : Nat) : Nat :=
  if teamTurns g then
    ((List.range n).filter (fun mate => teamOf g mate == teamOf g seat)).foldl
      (fun best mate => min best (rank n active mate)) n
  else rank n active seat

theorem triggerOrderKey_same_team (g : Game) (n active a b : Nat)
    (hs : teamTurns g = true) (ht : teamOf g a = teamOf g b) :
    triggerOrderKey g n active a = triggerOrderKey g n active b := by
  simp [triggerOrderKey, hs, ht]

def wsys (abil : GO → List GPat) : WinSys WG (Nat × Nat) where
  sba := wstepL abil
  applies := fun s => applies (lay s.tyOf s.ty s.pt s.g)
  μ := fun s => μ s.g
  dec := fun s h => by
    show μ (wstepL abil s).g < μ s.g
    unfold wstepL; rw [if_pos h]; unfold wstep; simp only; rw [if_pos h, ← μ_setTY s.tyOf s.ty s.g, ← μ_setPT s.pt (setTY s.tyOf s.ty s.g)]; exact dec _ h
  idle := fun s h => by unfold wstepL; rw [if_neg (by simp [h])]
  orderKey := fun s => triggerOrderKey s.g
  pend := fun s => chosen s.g (s.pend.filter (waitingAccepted s (lay s.tyOf s.ty s.pt s.g)))   -- 603.3c (R34): a modal trigger with no legal mode is removed
  stackOf := (·.stack)
  -- the window ends on the recomputed board (so the stored P/T are the layered ones)
  withStack := fun s st =>
    let g := lay s.tyOf s.ty s.pt s.g
    { s with g, stack := st, pend := [], plog := s.plog ++ s.pend.filter (waitingAccepted s g),
             modes := s.modes ++ modeRec s g, modalAnn := s.modalAnn ++ modalAnnouncements s g }
  pend_clear := fun _ _ => by simp [chosen]
  putIdle := fun s _ h => by show applies (lay s.tyOf s.ty s.pt (lay s.tyOf s.ty s.pt s.g)) = false; rw [lay_idem _ _ _ s.tyS s.ptIdem]; exact h

/-- a property kept by recomputation and by a plain SBA round is kept by a layered round -/
theorem wstepL_pres (abil : GO → List GPat) (P : WG → Prop) (hr : ∀ s, P s → P { s with g := setPT s.pt s.g })
    (ht : ∀ s, P s → P { s with g := setTY s.tyOf s.ty s.g })
    (hw : ∀ s, P s → P (wstep abil s)) (s : WG) (h : P s) : P (wstepL abil s) := by
  unfold wstepL; split
  · exact hw _ (hr _ (ht s h))
  · exact h

/-- 117.5 for the real game: after the window, nothing to do before priority. -/
theorem game_window_ready (abil : GO → List GPat) (n active : Nat) (s : WG) :
    applies (window (wsys abil) n active s).g = false ∧ (window (wsys abil) n active s).pend = [] :=
  ⟨sbaFix_done (wsys abil).toSBASys s, chosen_eq_nil _ _ (window_ready (wsys abil) n active s).2⟩

/-- A source-bearing trigger key, using the stack encoding shared by
printed, granted, delayed, ward, cascade and keyword triggers. Game-inherent
triggers carry a subject in the source position. -/
def sourcedTrigger (key : Nat × Nat) : Bool :=
  !isGT key && key.2 != 0 && (key.2 % 2 == 0 || isCasc key || isKT key)

/-- There can be unannounced triggered entries on the stack that have
no record yet. For recorded entries, keep the oldest occurrences as
the normal stack synchronizer does after an entry resolves. -/
def hasUncopiedStackOccurrence (s : WG) (key : Nat × Nat) : Bool :=
  if s.eAbilityCopies.isEmpty then s.stack.contains key
  else
    let occurrences := s.stack.count key
    let records := s.etg.filter (·.2.1 == key)
    let live := records.drop (records.length - occurrences)
    live.countP (fun record => s.eAbilityCopies.contains record.1) < occurrences

def siegeHasLocalPendingTrigger (s : WG) (source : Nat) : Bool :=
  let fromSource := fun key : Nat × Nat => key.1 == source && sourcedTrigger key
  s.stack.any (fun key => fromSource key && hasUncopiedStackOccurrence s key) ||
    s.pend.any (fun waiting => fromSource waiting.ab && waitingAccepted s s.g waiting)

/-- Keyword flag of a chapter symbol, parameterized by the chapter number. -/
def kwChapter : Nat := 200

def chapterTrigger (g : Game) (key : Nat × Nat) : Bool :=
  !isGT key && isKT key && (g.kwT[ktJ key]?).any (·.flag == kwChapter)

def sagaHasLocalPendingTrigger (s : WG) (source : Nat) : Bool :=
  let fromSource := fun key : Nat × Nat => key.1 == source && chapterTrigger s.g key
  s.stack.any (fun key => fromSource key && hasUncopiedStackOccurrence s key) ||
    s.pend.any (fun waiting => fromSource waiting.ab && waitingAccepted s s.g waiting)

def sbaTriggerSource (o : GO) : Bool :=
  o.p.siege || o.p.sagaFinal.isSome

/-- Battle and Saga protection share the SBA flag. A Saga needs a
chapter trigger, while a Siege can have any qualifying source trigger. -/
def sbaHasLocalPendingTrigger (s : WG) (o : GO) : Bool :=
  (o.p.siege && siegeHasLocalPendingTrigger s o.p.id) ||
    (o.p.sagaFinal.isSome && sagaHasLocalPendingTrigger s o.p.id)

/-- Other active Grand Melee stacks share the battlefield. The
reader receives their qualifying sources as window-local context. -/
def concurrentSiegeTriggersTag : Nat := 207

def setConcurrentSiegeTriggers (g : Game) (sources : List Nat) : Game :=
  { g with ext := fun tag => if tag = concurrentSiegeTriggersTag then
      sources.map (fun id => [Int.ofNat id]) else g.ext tag }

def siegeHasPendingTrigger (s : WG) (source : Nat) : Bool :=
  siegeHasLocalPendingTrigger s source ||
    (s.g.ext concurrentSiegeTriggersTag).contains [(source : Int)]

def syncSiegePendingObject (s : WG) (o : GO) : GO :=
  if onBf o && sbaTriggerSource o then
    { o with p := { o.p with chapterPending := sbaHasLocalPendingTrigger s o ||
        (s.g.ext concurrentSiegeTriggersTag).contains [(o.p.id : Int)] } }
  else o

/-- An ability keeps the designations if its source has space sculptor.
For a departed battlefield source, use its saved printed keyword data. -/
def sectorAbility (g : Game) (key : Nat × Nat) : Bool :=
  if key.2 == 0 || isGT key then false else
    match (objById g key.1).filter (fun source => source.zone != .phased) with
    | some source => KwSector.spaceSculptor g source
    | none => (g.lki.reverse.find? (·.id == key.1)).any fun source =>
      source.kwp.any (·.1 == KwSector.kwSpaceSculptor)

def sectorAbilityPending (g : Game) (s : WG) : Bool :=
  s.stack.any (sectorAbility g) ||
    s.pend.any (fun waiting => sectorAbility g waiting.ab && waitingAccepted s g waiting)

/-- Other Grand Melee stacks may still carry a sculptor's ability. -/
def concurrentSectorAbilityTag : Nat := 215

def setConcurrentSectorAbility (g : Game) (retained : Bool) : Game :=
  { g with ext := fun tag =>
      if tag = concurrentSectorAbilityTag then (if retained then [[1]] else []) else g.ext tag }

def prioritySectorRows (s : WG) : List (List Int) :=
  let layered := lay s.tyOf s.ty s.pt s.g
  let retained := sectorAbilityPending layered s || !(s.g.ext concurrentSectorAbilityTag).isEmpty
  (KwSector.refreshSectors layered retained).ext KwSector.secTag

/-- Refresh the priority window's pending-ability protection and
sector choices against the incoming board and stack. -/
def syncSiegePending (s : WG) : WG :=
  let rows := prioritySectorRows s
  let ext := if rows == s.g.ext KwSector.secTag then s.g.ext
    else fun tag => if tag = KwSector.secTag then rows else s.g.ext tag
  { s with g := { s.g with objs := s.g.objs.map (syncSiegePendingObject s), ext } }

@[simp] theorem syncSiegePending_ext_other (s : WG) (tag : Nat) (other : tag ≠ KwSector.secTag) :
    (syncSiegePending s).g.ext tag = s.g.ext tag := by
  by_cases same : prioritySectorRows s = s.g.ext KwSector.secTag <;>
    simp [syncSiegePending, same, other]

theorem syncSiegePending_sector (s : WG) :
    (syncSiegePending s).g.ext KwSector.secTag = prioritySectorRows s := by
  by_cases same : prioritySectorRows s = s.g.ext KwSector.secTag <;>
    simp [syncSiegePending, same]

/-- A qualifying ability on the stack preserves existing sector
assignments after the last sculptor permanent leaves. -/
theorem prioritySectors_retain (s : WG)
    (noSculptor : let g := lay s.tyOf s.ty s.pt s.g
      KwSector.sculptorOn (KwSector.spaceSculptor g) g = false)
    (ability : let g := lay s.tyOf s.ty s.pt s.g
      s.stack.any (sectorAbility g) = true) :
    (syncSiegePending s).g.ext KwSector.secTag = s.g.ext KwSector.secTag := by
  rw [syncSiegePending_sector]
  dsimp only at noSculptor ability
  simp only [prioritySectorRows, sectorAbilityPending, ability, Bool.true_or, KwSector.refreshSectors,
    noSculptor, Bool.false_eq_true, ite_false, ite_true]
  rfl

theorem syncSiegePending_measure (s : WG) : Gm.μ (syncSiegePending s).g = Gm.μ s.g := by
  unfold syncSiegePending Gm.μ Gm.M
  simp only [List.map_map]
  congr 2
  apply List.map_congr_left
  intro o _
  simp only [Function.comp_apply]
  unfold syncSiegePendingObject
  split <;> rfl

theorem siegeHasPendingTrigger_of_stack (s : WG) (key : Nat × Nat)
    (present : key ∈ s.stack) (triggered : sourcedTrigger key = true)
    (original : hasUncopiedStackOccurrence s key = true) :
    siegeHasPendingTrigger s key.1 = true := by
  have matched : (s.stack.any fun entry =>
    (entry.1 == key.1 && sourcedTrigger entry) && hasUncopiedStackOccurrence s entry) = true :=
    List.any_eq_true.mpr ⟨key, present, by simp [triggered, original]⟩
  simp [siegeHasPendingTrigger, siegeHasLocalPendingTrigger, matched]

theorem siegeHasPendingTrigger_of_waiting (s : WG) (w : Waiting (Nat × Nat))
    (present : w ∈ s.pend) (triggered : sourcedTrigger w.ab = true)
    (accepted : waitingAccepted s s.g w = true) :
    siegeHasPendingTrigger s w.ab.1 = true := by
  have matched : (s.pend.any fun waiting =>
    (waiting.ab.1 == w.ab.1 && sourcedTrigger waiting.ab) && waitingAccepted s s.g waiting) = true :=
    List.any_eq_true.mpr ⟨w, present, by simp [triggered, accepted]⟩
  simp [siegeHasPendingTrigger, siegeHasLocalPendingTrigger, matched]

/-- Check priority on the board with the current Siege protection.
This reuses the ordinary layered, terminating SBA window. -/
def siegePriorityWindow (abil : GO → List GPat) (n active : Nat) (s : WG) : WG :=
  window (wsys abil) n active (syncSiegePending s)

theorem siegePriorityWindow_ready (abil : GO → List GPat) (n active : Nat) (s : WG) :
    Gm.applies (siegePriorityWindow abil n active s).g = false ∧
      (siegePriorityWindow abil n active s).pend = [] :=
  game_window_ready abil n active (syncSiegePending s)

/-- For a battlefield Saga carrying its final-chapter number, the SBA
flag follows its chapter triggers and the other active stacks. -/
theorem sagaPending_sync (s : WG) (o : GO) (battlefield : onBf o = true)
    (saga : o.p.sagaFinal.isSome = true) (ordinary : o.p.siege = false) :
    (syncSiegePendingObject s o).p.chapterPending =
      (sagaHasLocalPendingTrigger s o.p.id ||
        (s.g.ext concurrentSiegeTriggersTag).contains [(o.p.id : Int)]) := by
  simp [syncSiegePendingObject, sbaTriggerSource, sbaHasLocalPendingTrigger,
    battlefield, saga, ordinary]

#guard
  let chapter : KT := { flag := kwChapter, pat := fun _ _ _ _ => none }
  let printed : SB.Perm :=
    { id := 2, name := 1, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false,
      sagaFinal := some 3, lore := 3 }
  let g : Game := { objs := [{ zone := .battlefield, p := printed }], pls := [], fresh := 3, kwT := [chapter] }
  let key : Nat × Nat := (2, kwKey 0 3 0 2)
  let copyOnly : WG :=
    { g, stack := [key], etg := [(0, key, [])], efresh := 1, eAbilityCopies := [0] }
  let check (s : WG) := siegePriorityWindow (fun _ => []) 2 0 s
  let waits := check { g, pend := [⟨0, key⟩] }
  let survives := check { g, stack := [key] }
  let leaves := check { survives with stack := [] }
  (findBf waits.g 2).isSome && waits.stack == [key] &&
    (findBf survives.g 2).isSome && (findBf leaves.g 2).isNone &&
    (findBf (check { g, stack := [(2, 2)] }).g 2).isNone &&
    (findBf (check copyOnly).g 2).isNone &&
    (objById leaves.g 3).any (·.zone == .graveyard)

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let creature : SB.Perm :=
    { id := 1, ctrl := 0, name := 10, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let sculptor := { creature with
    id := 10, name := 11, creatureOrBattle := false, ctype := 2 ^ SB.CT.artifact, kwp := [(KwSector.kwSpaceSculptor, 0)] }
  let battlefield (p : SB.Perm) : GO := { zone := .battlefield, p }
  let picks := fun key => if key == (1, KwSector.sectorPickKey 2) then 2 else 1
  let controlled := { battlefield { creature with id := 2 } with owner := 1 }
  let objects := [battlefield creature, battlefield sculptor, controlled]
  let input : Game := { objs := objects, pls := [player, player], fresh := 11, picks,
                        ctleffs := [(2, 1, .game)] }
  let check (s : WG) := siegePriorityWindow (fun _ => []) 2 0 s
  let assigned := (check { g := input }).g
  let sourceGone := moveBf assigned 10 .graveyard
  let liveAbility := (check { g := sourceGone, stack := [(10, 1)] }).g
  let gone := (check { g := liveAbility }).g
  (assigned.ext KwSector.secTag).map List.head? == [some 2, some 1] &&
    KwSector.sectorOf assigned 1 == some 1 && KwSector.sectorOf assigned 2 == some 2 &&
    liveAbility.ext KwSector.secTag == assigned.ext KwSector.secTag &&
    (gone.ext KwSector.secTag).isEmpty

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let body : SB.Perm :=
    { id := 1, name := 10, ctrl := 0, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let key : Nat × Nat := (1, 2)
  let g : Game := { objs := [{ zone := .battlefield, p := body }], pls := [player, player], fresh := 2 }
  let grant : KE := { id := 1, e := ⟨.ability, 1, 0, 0, id⟩
                      p := fun abilities => abilities ++ [(KwSector.kwSpaceSculptor, 0)] }
  let remove : KE := { id := 1, e := ⟨.ability, 2, 0, 0, id⟩, p := fun _ => [] }
  let given := { g with kweffs := [grant] }
  let removed := { g with kweffs := [grant, remove] }
  let dying := { given with objs := [{ zone := .battlefield, p := { body with damage := 2 } }] }
  sectorAbility given key && sectorAbility (moveBf given 1 .graveyard) key &&
    sectorAbility (moveFirst (fun o => o.p.id == 1) .exile given) key &&
    sectorAbility (Gm.step dying) key &&
    !sectorAbility (moveBf removed 1 .graveyard) key

/-- triggers collected by an SBA round are kept until the window puts them on the stack. -/
theorem wstep_keeps (abil : GO → List GPat) (s : WG) (x : Waiting (Nat × Nat)) (h : x ∈ s.pend) :
    x ∈ (wstep abil s).pend := by
  unfold wstep; split
  · exact List.mem_append_left _ h
  · exact h

/-- an SBA death's own trigger is collected into the waiting list by that round. -/
theorem death_trigger_waits (abil : GO → List GPat) (s : WG) (o : GO) (k : Nat) (p : GPat)
    (ho : o ∈ s.g.objs) (hb : onBf o = true) (hd : dies (bfView s.g) o.p = true)
    (hk : (abil o)[k]? = some p)
    (hp : ∀ n, p o (.zone o.p.id n .battlefield .graveyard) = true)
    (hdz : dieZ o = .graveyard) (hth : trigHas s.g o k = true)
    (h1 : s.wonce (o.p.id, 2 * k + 2) = false) (hif : s.wif (o.p.id, 2 * k + 2) (step s.g) = true) (hrg : (bfView s.g).dout o.p.id = 0) :
    ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ ∈ (wstep abil s).pend := by
  obtain ⟨n, hn, hc⟩ := sba_death_triggers abil s.g o k p ho hb hd hk hp hdz hth hrg
  have happ : applies s.g = true := by
    unfold applies SB.applies; simp only [Bool.or_eq_true]
    refine Or.inl (Or.inl (Or.inl (Or.inr (List.any_eq_true.mpr ⟨o.p, ?_, hd⟩))))
    simp only [bfView, bfViewB, List.mem_map, List.mem_filter]; exact ⟨o, ⟨ho, hb⟩, rfl⟩
  unfold wstep; rw [if_pos happ]; simp only
  apply List.mem_append_right
  apply List.mem_append_left
  refine List.mem_filter.mpr ⟨TrigMulti.more_keeps _ _ _ (TrigMulti.onceT_keeps _ _ _ _ ?_ (.inl h1)), by simpa using hif⟩
  simp only [collect, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
  exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ hn), hc⟩

end CR.Gm

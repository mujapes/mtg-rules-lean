import CR.GameValidAll
import CR.Leave
set_option linter.deprecated false
/-!
# 800.4a inside the whole-game flow: a player who has left takes their things with them

When a player leaves a multiplayer game (lost = true):
(1) every object they OWN leaves the game;
(2) control-changing effects giving them control end (control returns to the owner);
(3) spells and abilities they control on the stack cease to exist; triggered abilities of
    theirs that wait to be put on the stack are dropped too;
(4) anything left under their control is exiled (nothing is, after (2)).
Done after every input (`lstep`), then SBAs/triggers (117.5) run again, e.g. an aura left
on an object that went with the player. Every whole-game invariant survives.
-/
namespace CR.GameLeaveAll
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

def owns (g : Game) (pl i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.owner == pl
def ctrls (g : Game) (pl i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.p.ctrl == pl

/-- A terminal departure reveals every card still hidden by foretell.
The reveal on any other departure is limited to its owner. -/
def revealDepartingForetold (g : Game) (pl : Nat) (ended : Bool) : Game :=
  let cards := g.dpile.reverse.filterMap fun (id, _, reason) =>
    if reason == 143 && (downOf g id).isSome then
      (objById g id).bind fun o =>
        if o.zone == .exile && (o.owner == pl || ended) then some id else none
    else none
  cards.foldl RevealLoop.revealOne g

def terminalDeparture (g : Game) : Bool :=
  let count := g.pls.length
  EffWinLose.globalDraw g ||
    (decide (2 ≤ count) && (decide ((alive count g).length ≤ 1) || teamOver count g))

def departedInfoTag : Nat := 194

structure PlayerInfo where
  life : Int
  poison : Nat
  handSize : Nat
  librarySize : Nat
deriving DecidableEq, Repr

def currentPlayerInfo (g : Game) (player : Nat) : PlayerInfo :=
  { life := lifeV g player
    poison := poisonV g player
    handSize := (g.objs.filter (isZ .hand player)).length
    librarySize := (g.objs.filter (isZ .library player)).length }

private def savedPlayerInfo (g : Game) (player : Nat) : Option PlayerInfo :=
  (g.ext departedInfoTag).findSome? fun
    | [seat, life, poison, hand, library] =>
      if seat == (player : Int) then
        some { life, poison := poison.toNat, handSize := hand.toNat, librarySize := library.toNat }
      else none
    | _ => none

/-- 800.4i: a configured effect can read a player’s last totals and
zone sizes after that player’s cards have been removed. -/
def playerInfo (g : Game) (player : Nat) : PlayerInfo :=
  if liveP g player then currentPlayerInfo g player
  else (savedPlayerInfo g player).getD (currentPlayerInfo g player)

private def rememberDepartedInfo (g : Game) (player : Nat) : List (List Int) :=
  if (savedPlayerInfo g player).isSome then g.ext departedInfoTag else
    let info := currentPlayerInfo g player
    g.ext departedInfoTag ++ [[(player : Int), info.life, (info.poison : Int),
      (info.handSize : Int), (info.librarySize : Int)]]

def removedAnteTag : Nat := 197

/-- 800.4a for one player on the stack/trigger state -/
def purge (pl : Nat) (s : WG) : WG :=
  let revealed := revealDepartingForetold s.g pl (terminalDeparture s.g)
  let records := fun tag =>
    if tag == RevealLoop.revTag then revealed.ext tag
    else if tag == departedInfoTag then rememberDepartedInfo s.g pl
    else s.g.ext tag
  let g' : Game := { s.g with objs := leaveObjs pl s.g.objs, evs := revealed.evs, ext := records }
  { s with g := g', stack := s.stack.filter (fun x => !owns s.g pl x.1 && !(!isSpell x && ctrls s.g pl x.1)), pend := s.pend.filter (fun w => w.ctrl != pl) }

theorem purge_keeps_last_player_info :
    let permanent : SB.Perm :=
      { id := 0, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false,
        legend := false, creatureOrBattle := true }
    let player : SB.Pl := { life := 8, poison := 3, drewEmpty := false, lost := true }
    let before : WG := { g :=
      { objs := [{ zone := .hand, p := permanent }, { zone := .library, p := { permanent with id := 1 } }]
        pls := [player], fresh := 2 } }
    let after := purge 0 (purge 0 before)
    after.g.objs.isEmpty = true ∧ playerInfo after.g 0 = ⟨8, 3, 1, 1⟩ := by
  decide

/-- The existing departure check also covers players in a global draw. -/
def lostAt (g : Game) (p : Nat) : Bool :=
  (g.pls[p]?).any (fun player => player.lost || EffWinLose.globalDraw g)

/-- 800.4a for every player who has left -/
def purgeAll (s : WG) : WG :=
  (List.range s.g.pls.length).foldl (fun s p => if lostAt s.g p then purge p s else s) s

/-! ## leaveObjs, unfolded -/

abbrev back := leaveBack

theorem mem_leave (pl : Nat) (os : List GO) (o' : GO) :
    o' ∈ leaveObjs pl os ↔ ∃ o ∈ os, (o.owner ≠ pl ∨ o.zone = .ante) ∧ back pl o = o' :=
  mem_leaveObjs pl os o'

@[simp] theorem back_id (pl o) : (back pl o).p.id = o.p.id := by unfold back leaveBack; split <;> rfl
@[simp] theorem back_zone (pl o) : (back pl o).zone = o.zone := by unfold back leaveBack; split <;> rfl
@[simp] theorem back_token (pl o) : (back pl o).token = o.token := by unfold back leaveBack; split <;> rfl
@[simp] theorem back_owner (pl o) : (back pl o).owner = o.owner := by unfold back leaveBack; split <;> rfl

theorem leave_ids (pl : Nat) (os : List GO) :
    (leaveObjs pl os).map (·.p.id) = (os.filter fun o => o.owner != pl || o.zone == .ante).map (·.p.id) := by
  unfold leaveObjs
  rw [List.map_map]
  apply List.map_congr_left
  intro o _
  exact back_id pl o

/-- The real object, rather than a settlement receipt, remains in ante. -/
theorem purge_keeps_ante (pl : Nat) (s : WG) (o : GO) (member : o ∈ s.g.objs) (ante : o.zone = .ante) :
    o ∈ (purge pl s).g.objs :=
  leave_ante pl s.g.objs o member ante

theorem purgeAll_keeps_ante (s : WG) (o : GO) (member : o ∈ s.g.objs) (ante : o.zone = .ante) :
    o ∈ (purgeAll s).g.objs := by
  unfold purgeAll
  generalize List.range s.g.pls.length = seats
  induction seats generalizing s with
  | nil => exact member
  | cons seat rest next =>
    simp only [List.foldl_cons]
    apply next
    split
    · exact purge_keeps_ante seat s o member ante
    · exact member

#guard
  let living : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let departed := { living with lost := true }
  let face : SB.Perm :=
    { id := 1, name := 1, ctrl := 1, tough := 2, damage := 0, dt := false, legend := false }
  let ante : GO := { zone := .ante, owner := 1, p := face }
  let hand : GO := { zone := .hand, owner := 1, p := { face with id := 2 } }
  let game : Game := { objs := [ante, hand], pls := [living, departed, living], fresh := 3 }
  let before : WG := { g := enableAnte game }
  let after := purgeAll before
  (objById after.g 1).any (fun o => o.zone == .ante && o.owner == 1) &&
    (objById after.g 2).isNone

/-- ids are unique, so the object with a given id is the only one -/
theorem nodup_same : ∀ (l : List GO), (l.map (·.p.id)).Nodup → ∀ a ∈ l, ∀ b ∈ l, a.p.id = b.p.id → a = b
  | [], _, a, ha, _, _, _ => by cases ha
  | x :: xs, h, a, ha, b, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp ha with ea | ha2 <;> rcases List.mem_cons.mp hb with eb | hb2
    · rw [ea, eb]
    · subst ea; exact absurd ⟨b, hb2, e.symm⟩ h.1
    · subst eb; exact absurd ⟨a, ha2, e⟩ h.1
    · exact nodup_same xs h.2 a ha2 b hb2 e

/-! ## every invariant survives one player's leaving -/

def WOK (s : WG) : Prop := Valid12 s.g ∧ WinOK s ∧ TokensOnBf s.g ∧ Valid₆ s

theorem purge_ok (pl : Nat) (s : WG) (h : WOK s) : WOK (purge pl s) := by
  obtain ⟨⟨h1, h2⟩, ⟨h4, h5, hp⟩, ht, h6⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro o' ho'
    obtain ⟨o, ho, _, rfl⟩ := (mem_leave pl _ o').mp ho'
    show (back pl o).p.id < s.g.fresh; simpa using h1 o ho
  · show ((leaveObjs pl s.g.objs).map (·.p.id)).Nodup
    rw [leave_ids]; exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h2
  · intro x hx hs
    simp only [purge, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
    obtain ⟨o, ho, hid, hz⟩ := h4 x hx.1 hs
    have hw : o.owner ≠ pl := by
      intro e; have := hx.2.1; simp only [owns, List.any_eq_false] at this
      exact this o ho (by simp [hid, e])
    exact ⟨back pl o, (mem_leave pl _ _).mpr ⟨o, ho, .inl hw, rfl⟩, by simp [hid], by simp [hz]⟩
  · intro o' ho'
    obtain ⟨o, ho, _, rfl⟩ := (mem_leave pl _ o').mp ho'
    have h5o := h5 o ho
    exact ⟨fun hz => by simpa using h5o.1 (by simpa using hz), by simpa using h5o.2⟩
  · intro w hw; exact hp w (List.mem_filter.mp hw).1
  · intro o' ho' hk
    obtain ⟨o, ho, _, rfl⟩ := (mem_leave pl _ o').mp ho'
    simpa using ht o ho (by simpa using hk)
  · intro o' ho' hz
    obtain ⟨o, ho, hw, rfl⟩ := (mem_leave pl _ o').mp ho'
    simp only [back_zone] at hz
    have he := h6 o ho hz
    simp only [purge, back_id, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨he, ?_, by simp [isSpell]⟩
    simp only [owns, List.any_eq_false]
    intro b hb hbe
    simp only [Bool.and_eq_true, beq_iff_eq] at hbe
    have := nodup_same _ h2 b hb o ho hbe.1
    subst this; exact (hw.resolve_right (by rw [hz]; decide)) hbe.2

theorem purgeAll_ok (s : WG) (h : WOK s) : WOK (purgeAll s) := by
  unfold purgeAll
  generalize List.range s.g.pls.length = ps
  induction ps generalizing s with
  | nil => exact h
  | cons p ps ih =>
    simp only [List.foldl_cons]; apply ih; split
    · exact purge_ok p s h
    · exact h

/-! ## what leaving does (all states) -/

/-- purging never touches who has lost -/
theorem purge_pls (pl : Nat) (s : WG) : (purge pl s).g.pls = s.g.pls := rfl

theorem purge_globalDraw (pl : Nat) (s : WG) :
    EffWinLose.globalDraw (purge pl s).g = EffWinLose.globalDraw s.g := rfl

theorem purge_keeps_clean (pl q : Nat) (s : WG)
    (h : ∀ o ∈ s.g.objs, o.zone ≠ .ante → o.owner ≠ q) :
    ∀ o ∈ (purge pl s).g.objs, o.zone ≠ .ante → o.owner ≠ q := by
  intro o' ho' notAnte
  obtain ⟨o, ho, _, rfl⟩ := (mem_leave pl _ o').mp ho'
  simpa using h o ho (by simpa using notAnte)

theorem purge_clean (pl : Nat) (s : WG) :
    ∀ o ∈ (purge pl s).g.objs, o.zone ≠ .ante → o.owner ≠ pl := by
  intro o' ho' notAnte
  obtain ⟨o, _, hw, rfl⟩ := (mem_leave pl _ o').mp ho'
  simpa using hw.resolve_right (by simpa using notAnte)

/-- 800.4a and 800.4n: after departure, only ante can contain an object
owned by the player who left. -/
theorem purgeAll_clean (s : WG) (p : Nat) (hp : lostAt s.g p = true) :
    ∀ o ∈ (purgeAll s).g.objs, o.zone ≠ .ante → o.owner ≠ p := by
  have hl : p < s.g.pls.length := by
    simp only [lostAt] at hp
    cases e : s.g.pls[p]? with
    | none => simp [e] at hp
    | some _ => exact (List.getElem?_eq_some_iff.mp e).1
  unfold purgeAll
  have key : ∀ (ps : List Nat) (t : WG), t.g.pls = s.g.pls →
      EffWinLose.globalDraw t.g = EffWinLose.globalDraw s.g →
      (p ∈ ps ∨ ∀ o ∈ t.g.objs, o.zone ≠ .ante → o.owner ≠ p) →
      ∀ o ∈ (ps.foldl (fun s p => if lostAt s.g p then purge p s else s) t).g.objs, o.zone ≠ .ante → o.owner ≠ p := by
    intro ps
    induction ps with
    | nil => intro t _ _ h; simpa using h
    | cons q qs ih =>
      intro t ht hd h
      simp only [List.foldl_cons]
      apply ih
      · split <;> simp [purge_pls, ht]
      · split <;> simp [purge_globalDraw, hd]
      · by_cases e : q = p
        · subst e; right
          rw [if_pos (show lostAt t.g q = true by rw [show lostAt t.g q = lostAt s.g q by simp [lostAt, ht, hd]]; exact hp)]; exact purge_clean q t
        · rcases h with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact absurd h.symm e
            · exact Or.inl h
          · right; split
            · exact purge_keeps_clean q p t h
            · exact h
  exact key _ s rfl rfl (Or.inl (List.mem_range.mpr hl))

/-- THEOREM (800.4a (3)): no triggered ability of a player who left waits to go on the stack -/
theorem purge_no_pend (pl : Nat) (s : WG) : ∀ w ∈ (purge pl s).pend, w.ctrl ≠ pl := by
  intro w hw; simpa using (List.mem_filter.mp hw).2

/-- THEOREM (800.4a (3)): nothing they owned, and no ability they controlled, stays on the stack -/
theorem purge_stack (pl : Nat) (s : WG) (x : Nat × Nat) (hx : x ∈ (purge pl s).stack) :
    owns s.g pl x.1 = false ∧ (isSpell x = false → ctrls s.g pl x.1 = false) := by
  simp only [purge, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
  refine ⟨hx.2.1, fun hs => ?_⟩
  have := hx.2.2; simp [hs] at this; exact this

/-! ## in the whole flow -/

/-- 603.10d/613.1b (R30, GAPS 318): a player loses control of every permanent whose recomputed
controller differs (old controller named) -/
def ctlLostEvs (g : Game) : List Event :=
  (g.objs.filter (fun o => o.zone == .battlefield && (ctlO g o).p.ctrl != o.p.ctrl)).map (fun o => .ctlLost o.p.id o.p.ctrl)

/-- the recomputation with its control-change events in the log -/
def ctlG (g : Game) : Game := { setCtl g with evs := g.evs ++ ctlLostEvs g }

/-- 613.1b: layer 2 committed: every permanent's controller recomputed from Game.ctleffs (R30: and
every loss of control logged, 603.10d) -/
def ctlW (s : WG) : WG := { s with g := ctlG s.g }

theorem ctlO_keep (g : Game) (o : GO) : (ctlO g o).p.id = o.p.id ∧ (ctlO g o).zone = o.zone ∧
    (ctlO g o).token = o.token ∧ (ctlO g o).owner = o.owner := by
  unfold ctlO; split
  · split <;> simp [SB.Perm.setF, removeRingBearer]
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem mem_setCtl {g : Game} {o : GO} (h : o ∈ (setCtl g).objs) : ∃ x ∈ g.objs, o = ctlO g x := by
  simp only [setCtl, List.mem_map] at h; obtain ⟨x, hx, e⟩ := h; exact ⟨x, hx, e.symm⟩

theorem setCtl_ids (g : Game) : (setCtl g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [setCtl, List.map_map]; apply List.map_congr_left; intro o _
  simp [(ctlO_keep g o).1, (ctlO_keep g o).2.1]

theorem ctlW_ok (s : WG) (h : WOK s) : WOK (ctlW s) := by
  obtain ⟨h12, ⟨h4, h5, hp⟩, ht, h6⟩ := h
  refine ⟨GameValid.transfer s.g _ (setCtl_ids s.g) rfl h12, ⟨?_, ?_, hp⟩, ?_, ?_⟩
  · intro x hx hs
    obtain ⟨o, ho, hi, hz⟩ := h4 x hx hs
    exact ⟨ctlO s.g o, List.mem_map_of_mem ho, by rw [(ctlO_keep _ _).1, hi], by rw [(ctlO_keep _ _).2.1, hz]⟩
  · intro o ho; obtain ⟨x, hx, rfl⟩ := mem_setCtl ho
    rw [(ctlO_keep _ _).2.1, (ctlO_keep _ _).2.2.1]; exact h5 x hx
  · intro o ho; obtain ⟨x, hx, rfl⟩ := mem_setCtl ho
    rw [(ctlO_keep _ _).2.1, (ctlO_keep _ _).2.2.1]; exact ht x hx
  · intro o ho; obtain ⟨x, hx, rfl⟩ := mem_setCtl ho
    rw [(ctlO_keep _ _).2.1, (ctlO_keep _ _).1]; exact h6 x hx

def pcs (s : FC) : CS :=
  let purged := ctlW (purgeAll s.cc.c.ps.s)
  { s.cc.c with ps.s := { purged with g := repairBattleRecords purged.g s.cc.prot } }

private def beforeDeparturePrune (R : Rules) (s : FC) : CC :=
  retireWalkerControlTargets s.cc { s.cc with c := settleC R (pcs s) }

def purgeKeepsController (R : Rules) (s : FC) (object : Nat) : Bool :=
  !combatControllerChanged s.cc (beforeDeparturePrune R s) object

def purgeFC (R : Rules) (s : FC) : FC :=
  let cc := prune (pruneChangedCreatureControllers false s.cc (beforeDeparturePrune R s))
  { s with cc := { cc with
    prot := repairProtector cc.c.ps.s.g cc.prot
    retiredDef := rememberDefenders s.cc cc } }

theorem purgeFC_remembers_removed_attacker (R : Rules) (s : FC) (attacker : Nat)
    (before : attacker ∈ s.cc.atk) (after : attacker ∉ (purgeFC R s).cc.atk) :
    (purgeFC R s).cc.retiredDef.lookup attacker = some (blkDef s.cc attacker) :=
  rememberDefenders_removed _ _ _ before after

theorem purgeFC_state (R : Rules) (s : FC) :
    (purgeFC R s).cc.c = settleC R (pcs s) := rfl

theorem purge_keeps_attacker_before_type_check (R : Rules) (s : FC) (id : Nat)
    (attacking : id ∈ s.cc.atk) (controller : purgeKeepsController R s id = true)
    (onBoard : onBfId (purgeFC R s).cc.c.ps.s.g id = true) :
    id ∈ (purgeFC R s).cc.atk := by
  have same : combatControllerChanged s.cc (beforeDeparturePrune R s) id = false := by
    simpa [purgeKeepsController] using controller
  have retained := unchanged_attacker_retained s.cc (beforeDeparturePrune R s) id attacking same
  exact List.mem_filter.mpr ⟨retained, onBoard⟩

/-- 702.143f: the departure step publishes the identity while the
foretold card is still available to the reveal operation. -/
theorem purge_reveals_foretold (s : WG) (pl id turn : Nat) (o : GO)
    (foretold : (id, turn, 143) ∈ s.g.dpile)
    (down : (downOf s.g id).isSome = true)
    (found : objById s.g id = some o)
    (exile : o.zone = .exile) (owner : o.owner = pl) :
    (id : Int) ∈ RevealLoop.revealed (purge pl s).g := by
  change (id : Int) ∈ RevealLoop.revealed (revealDepartingForetold s.g pl (terminalDeparture s.g))
  unfold revealDepartingForetold
  apply RevealLoop.foldl_has
  apply List.mem_filterMap.mpr
  exact ⟨(id, turn, 143), by simpa using foretold, by simp [down, found, exile, owner]⟩

/-- On a departure that ends the game, foretell also reveals the
remaining players' cards. -/
theorem terminal_purge_reveals_foretold (s : WG) (pl id turn : Nat) (o : GO)
    (terminal : terminalDeparture s.g = true)
    (foretold : (id, turn, 143) ∈ s.g.dpile)
    (down : (downOf s.g id).isSome = true)
    (found : objById s.g id = some o) (exile : o.zone = .exile) :
    (id : Int) ∈ RevealLoop.revealed (purge pl s).g := by
  change (id : Int) ∈ RevealLoop.revealed (revealDepartingForetold s.g pl (terminalDeparture s.g))
  unfold revealDepartingForetold
  apply RevealLoop.foldl_has
  apply List.mem_filterMap.mpr
  exact ⟨(id, turn, 143), by simpa using foretold, by simp [down, found, exile, terminal]⟩

theorem purgeAll_stack_sub (s : WG) : (purgeAll s).stack.Sublist s.stack := by
  unfold purgeAll
  generalize List.range s.g.pls.length = seats
  induction seats generalizing s with
  | nil => exact List.Sublist.refl _
  | cons seat seats ih =>
    simp only [List.foldl_cons]
    split
    · exact (ih _).trans List.filter_sublist
    · exact ih _

/-- 405.6h and 800.4a: the departure phase of the input immediately
removes objects outside ante owned by each player who left and preserves the
order of remaining stack entries. Priority-window triggers are processed separately. -/
theorem leave_no_stack (s : FC) (seat : Nat) (departed : lostAt s.cc.c.ps.s.g seat = true) :
    (pcs s).ps.s.stack.Sublist s.cc.c.ps.s.stack ∧
      ∀ o ∈ (pcs s).ps.s.g.objs, o.zone ≠ .ante → o.owner ≠ seat := by
  refine ⟨purgeAll_stack_sub _, ?_⟩
  intro o present notAnte
  obtain ⟨before, earlier, rfl⟩ := mem_setCtl present
  rw [(ctlO_keep _ _).2.2.2]
  exact purgeAll_clean _ _ departed before earlier (by simpa only [(ctlO_keep _ _).2.1] using notAnte)

/-- 704.5y: after leaving and control changes have settled, an invalid designation on
an unattacked battle is replaced by its controller's choice in the combat state. -/
theorem purgeFC_repairs_protector (R : Rules) (s : FC) (battle old : Nat) (p : SB.Perm)
    (hp : s.cc.prot battle = some old)
    (ho : permOf (purgeFC R s).cc.c.ps.s.g battle = some p)
    (hb : p.hasType SB.CT.battle = true)
    (ha : (allAttackedBattleIds (purgeFC R s).cc.c.ps.s.g).contains battle = false)
    (hbad : protOK (purgeFC R s).cc.c.ps.s.g battle old = false) :
    (purgeFC R s).cc.prot battle = protPick (purgeFC R s).cc.c.ps.s.g battle :=
  repair_invalid_unattacked _ _ _ _ _ ho hb ha hp hbad

/-- 310.11/310.12a: some Siege on the battlefield has no protector yet: its controller must choose
one (as it enters) before anything else happens -/
def needProt (s : FC) : Bool := (bfView s.cc.c.ps.s.g).bf.any fun p => p.siege && s.cc.prot p.id == none

def _root_.CR.GameValidAll.FIn.isProt : FIn → Bool
  | .protect _ _ _ => true
  | _ => false

/-- 608.2g: an input that uses a free-cast permission (casts an object Game.fcast names) -/
def _root_.CR.GameValidAll.FIn.freeIn (g : Game) : FIn → Bool
  | .castC i _ _ _ _ _ _ _ => g.fcast.any (fun f => f.2.1 == i)
  | _ => false

/-- 608.2g: the free-cast window is open: a resolution let a player cast something now -/
def waitF (s : FC) : Bool := !s.cc.c.ps.s.g.fcast.isEmpty

/-- 608.2g: the window closes (the player casts nothing more): permissions end, fallbacks apply
(701.57a: the discovered card into the hand), then SBAs and triggers (117.5) -/
def dropFC (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) : FC :=
  { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc { s.cc with c := dropC s.cc.c } }

/-- 603.3d + 115.10 before anyone gets priority: announce-and-collect until nothing new is logged
(the input's own rounds, a step-start window, the 800.4a window), with the choices made so far -/
def annFC (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) : FC :=
  if s.cc.c.ps.stepDone then s
  else { s with cc := annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active annFuel s.cc }

/-- Putting waiting abilities on the stack preserves a designation made during settling. -/
theorem annFC_protector (R ctr cpy dest tgt legal X) (s : FC) :
    (annFC R ctr cpy dest tgt legal X s).cc.prot = s.cc.prot := by
  unfold annFC
  split
  · rfl
  · exact annLoop_ind _ _ _ _ _ _ _ _ (fun cc => cc.prot = s.cc.prot) (fun cc h => h) _ _ rfl

/-- an announce round keeps FCOK, priority bookkeeping and leaves a settled game -/
theorem annFC_all (R ctr cpy dest tgt legal X) (s : FC) (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (annFC R ctr cpy dest tgt legal X s) ∧ FCPrio R.table.n (annFC R ctr cpy dest tgt legal X s) ∧
      Settled (annFC R ctr cpy dest tgt legal X s) := by
  unfold annFC; split
  · exact ⟨h, hp, hs⟩
  · rename_i hd
    have hP := annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => (Inv cc.c ∧ Valid₆ cc.c.ps.s ∧ CombatOK cc) ∧ PrioOK R.table.n cc.c ∧
        (Gm.applies cc.c.ps.s.g = false ∧ cc.c.ps.s.pend = []))
      (fun cc hc =>
        have r := fcAgain_ok (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active cc hc.1.1 hc.1.2.1
        ⟨⟨r.1, r.2, cmove_combat _ ctr cpy dest _ legal X _ _⟩,
         cmove_prio (rulesC s R) ctr cpy dest (tgtC s tgt) legal X _ _ hc.2.1,
         game_window_ready (rulesC s R).abil R.table.n s.pos.active _⟩)
      annFuel s.cc ⟨h, hp.1, hs (by simpa using hd)⟩
    exact ⟨hP.1, ⟨hP.2.1, hp.2⟩, fun _ => hP.2.2⟩

/-- 702.145d/g (R34, GAPS 341): "any time" a permanent with daybound/nightbound is controlled and it is neither
day nor night, it becomes day/night: checked after every input on the board it leaves (card data RCtx.dnBecome);
the designation (FC.dn). R35 (GAPS 341, 702.145c/f "any time it's night/day"): then the permanents that
day/night transforms (card data RCtx.dnFlipL, on this board) are transformed: bookkeeping on Game.tback only,
as at the untap step (GameValidAllP1.dnEnter). R37 (GAPS 347/350): through dnTf (new timestamp 613.7g, face data
712.8d/e); a permanent that stops being a creature leaves combat (506.4, prune) -/
def dnFC (X : RCtx) (s : FC) : FC :=
  { s with dn := X.dnBecome s.cc.c.ps.s.g s.dn,
           cc := prune { s.cc with c := setGame (dnTf X (X.dnFlipL (X.dnBecome s.cc.c.ps.s.g s.dn) s.cc.c.ps.s.g) s.cc.c.ps.s.g) s.cc.c } }

/-- one input of the full game: the flow step (incl. 800.4a no-say), then 800.4a leaving, then
603.3d announcements until nothing new is logged -/
def lstep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn) : FC :=
  if gameOver R.table.n s || (needProt s && !i.isProt) then s
  -- 608.2g: while a resolution's free casts wait, the only inputs are those casts; anything else
  -- (e.g. a pass) means the player casts nothing more and the window closes
  else if waitF s && !(i.freeIn s.cc.c.ps.s.g) then annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X (dropFC R ctr cpy dest tgt legal X s)))
  -- R35: the day/night check and its transforms come before the purge's window (settleC: layers, SBAs, triggers)
  else annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)))

/-- A normal accepted input leaves the repaired designation in the next game state,
after the final announcement rounds. -/
theorem lstep_protector (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (h : (gameOver R.table.n s || (needProt s && !i.isProt)) = false) (hf : waitF s = false) :
    (lstep R ctr cpy dest tgt legal X a s i).cc.prot =
      (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).cc.prot := by
  simp only [lstep, h, Bool.false_eq_true, ite_false, hf, Bool.false_and, annFC_protector]

def lrun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (lstep R ctr cpy dest tgt legal X a) s

theorem purgeFC_all (R : Rules) (s : FC) (h : FCOK s) (hp : FCPrio R.table.n s) :
    FCOK (purgeFC R s) ∧ FCPrio R.table.n (purgeFC R s) ∧ Settled (purgeFC R s) := by
  obtain ⟨⟨h12, hw, ht⟩, h6, _⟩ := h
  have hw' := ctlW_ok _ (purgeAll_ok s.cc.c.ps.s ⟨h12, hw, ht, h6⟩)
  let before : CS := { s.cc.c with ps.s := ctlW (purgeAll s.cc.c.ps.s) }
  have edited : Inv (pcs s) ∧ Valid₆ (pcs s).ps.s := by
    exact ⟨setGame_inv (repairBattleRecords before.ps.s.g s.cc.prot) before
        ⟨hw'.1, hw'.2.1, hw'.2.2.1⟩ rfl rfl rfl,
      v6_of_back _ _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) hw'.2.2.2⟩
  have hok := settleC_ok R (pcs s) edited.1 edited.2
  refine ⟨⟨hok.1, hok.2, prune_ok _⟩, ⟨settleC_prio R _ hp.1, hp.2⟩, ?_⟩
  intro hd
  change (settleC R (pcs s)).ps.stepDone = false at hd
  change Gm.applies (settleC R (pcs s)).ps.s.g = false ∧ (settleC R (pcs s)).ps.s.pend = []
  generalize pcs s = c at hd ⊢
  by_cases hc : c.ps.stepDone = true
  · simp [settleC, hc] at hd
  · exact settleC_settled R c (by simpa using hc)

theorem dropFC_all (R ctr cpy dest tgt legal X) (s : FC) (h : FCOK s) (hp : FCPrio R.table.n s) :
    FCOK (dropFC R ctr cpy dest tgt legal X s) ∧ FCPrio R.table.n (dropFC R ctr cpy dest tgt legal X s) ∧
      Settled (dropFC R ctr cpy dest tgt legal X s) := by
  have l := dropC_ok s.cc.c h.1 h.2.1
  let closed := { s.cc with c := dropC s.cc.c }
  have r := fcRound_ok R ctr cpy dest tgt legal X s.pos.active s.cc closed l.1 l.2
  exact ⟨⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩,
    ⟨fcRound_prio R ctr cpy dest tgt legal X s.pos.active s.cc closed (dropC_prio _ _ hp.1), hp.2⟩,
    fun _ => game_window_ready R.abil R.table.n s.pos.active _⟩

/-- R35: the "any time" day/night step keeps every loop invariant (R37: objects change in place, combat pruned);
settledness is restored by the purge's window that follows -/
theorem dnFC_all (n : Nat) (X : RCtx) (t : FC) (h : FCOK t) (hp : FCPrio n t) :
    FCOK (dnFC X t) ∧ FCPrio n (dnFC X t) := by
  have e := dnTf_ok X (X.dnFlipL (X.dnBecome t.cc.c.ps.s.g t.dn) t.cc.c.ps.s.g) t.cc.c h.1 h.2.1
  exact ⟨⟨e.1, e.2, prune_ok _⟩, hp⟩

theorem lstep_all (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (lstep R ctr cpy dest tgt legal X a s i) ∧ FCPrio R.table.n (lstep R ctr cpy dest tgt legal X a s i) ∧
      Settled (lstep R ctr cpy dest tgt legal X a s i) := by
  unfold lstep; split
  · exact ⟨h, hp, hs⟩
  · split
    · have g0 := dropFC_all R ctr cpy dest tgt legal X s h hp
      have g := dnFC_all _ X _ g0.1 g0.2.1
      have r0 := purgeFC_all R _ g.1 g.2
      exact annFC_all R ctr cpy dest tgt legal X _ r0.1 r0.2.1 r0.2.2
    · have g0 := grun_all R ctr cpy dest tgt legal X a [i] s h hp hs
      simp only [grun, List.foldl_cons, List.foldl_nil] at g0
      have g := dnFC_all _ X _ g0.1 g0.2.1
      have r0 := purgeFC_all R _ g.1 g.2
      exact annFC_all R ctr cpy dest tgt legal X _ r0.1 r0.2.1 r0.2.2
/-- THEOREM: whole games with players leaving keep every invariant (FCOK, priority, 117.5) -/
theorem lrun_all (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCPrio R.table.n s → Settled s →
      FCOK (lrun R ctr cpy dest tgt legal X a is s) ∧ FCPrio R.table.n (lrun R ctr cpy dest tgt legal X a is s) ∧
      Settled (lrun R ctr cpy dest tgt legal X a is s)
  | [], _, h, hp, hs => ⟨h, hp, hs⟩
  | i :: is, s, h, hp, hs => by
    have r := lstep_all R ctr cpy dest tgt legal X a s i h hp hs
    exact lrun_all R ctr cpy dest tgt legal X a is _ r.1 r.2.1 r.2.2

/-- THEOREM (104.2a): once the game is over nothing changes any more -/
theorem lrun_over (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    gameOver R.table.n s = true → lrun R ctr cpy dest tgt legal X a is s = s
  | [], _, _ => rfl
  | i :: is, s, h => by
    have e : lstep R ctr cpy dest tgt legal X a s i = s := by simp [lstep, h]
    simp only [lrun, List.foldl_cons, e]
    exact lrun_over R ctr cpy dest tgt legal X a is s h

end CR.GameLeaveAll

import CR.Game
import CR.Turn
import CR.GameActivate
import CR.GameCards
import CR.GameCast
import CR.GameCombatStep
import CR.GameAttach
import CR.GameMove
import CR.GamePass
import CR.GameSpell
import CR.GameTap
import CR.GameToken
import CR.PrepareOne
import CR.GameValidP1
-- part 2 of CR.GameValid (lines 251-484 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValid
open CR.Gm CR.SB

theorem transfer_fresh_le (g g' : Game) (hi : g'.objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)))
    (hf : g.fresh ≤ g'.fresh) (h : Valid12 g) : Valid12 g' := by
  have hid : g'.objs.map (·.p.id) = g.objs.map (·.p.id) := by
    have := congrArg (List.map Prod.fst) hi; simp only [List.map_map] at this; exact this
  constructor
  · intro o ho
    have : o.p.id ∈ g.objs.map (·.p.id) := hid ▸ List.mem_map_of_mem ho
    obtain ⟨x, hx, e⟩ := List.mem_map.mp this
    rw [← e]; exact Nat.lt_of_lt_of_le (h.1 x hx) hf
  · unfold Valid₂; rw [hid]; exact h.2

theorem transfer (g g' : Game) (hi : g'.objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)))
    (hf : g'.fresh = g.fresh) (h : Valid12 g) : Valid12 g' :=
  transfer_fresh_le g g' hi (Nat.le_of_eq hf.symm) h

theorem renewSelected_valid (q : GO → Bool) (z : Zone) (before moved : Game)
    (valid : Valid12 moved) : Valid12 (StickerClock.renewSelected q z before moved) :=
  transfer_fresh_le moved _ rfl (StickerClock.renewSelected_fresh_le q z before moved) valid

/-- 510: a combat damage step (any assignment) keeps the game valid -/
theorem damageStep_valid (g : Game) (ds asg) (h : Valid12 g) : Valid12 (damageStep g ds asg) :=
  transfer_fresh_le g _ (runPrims_keeps_ids 0 _ g).1 (runPrims_keeps_ids 0 _ g).2 h

/-- any effect primitive sequence (damage, life, counters, ...) keeps the game valid -/
theorem runPrims_valid (src : Nat) (ps : List Prim) (g : Game) (h : Valid12 g) : Valid12 (runPrims src g ps) :=
  transfer_fresh_le g _ (runPrims_keeps_ids src ps g).1 (runPrims_keeps_ids src ps g).2 h

theorem onObj_valid (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone)
    (h : Valid12 g) : Valid12 (onObj g i f) := by
  refine transfer g (onObj g i f) ?_ rfl h
  unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split <;> simp [(hf o).1, (hf o).2]

/-- 614.12 (R28): the entry fix keeps ids and zones, so an effect putting a card onto the battlefield
keeps the game valid -/
theorem mvBf_valid (g : Game) (t : Nat) (h : Valid12 (mvBf0 g t)) : Valid12 (mvBf g t) := by
  rcases mvBf_cases g t with e | e <;> rw [e]
  · exact h
  · refine transfer (mvBf0 g t) _ ?_ rfl h
    simp only [entFixGame_objs, List.map_map]; apply List.map_congr_left; intro o _; simp

/-- R30: the entry fix of an effect moving a card keeps ids and zones, so the game stays valid -/
theorem entZ_valid (z : Zone) (g0 g : Game) (h : Valid12 g) : Valid12 (entZ z g0 g) := by
  rcases entZ_cases z g0 g with e | e <;> rw [e]
  · exact h
  · refine transfer g _ ?_ rfl h
    simp only [entFixGame_objs, List.map_map]; apply List.map_congr_left; intro o _; simp

/-- 701.26 tap / untap keeps the game valid -/
theorem setTap_valid (g : Game) (t : Nat) (on : Bool) (h : Valid12 g) : Valid12 (setTap g t on) := by
  unfold setTap; split
  · exact h
  · split
    · exact h
    · exact onObj_valid g t _ (fun _ => ⟨rfl, rfl⟩) h


theorem loyG_valid (g : Game) (src : Nat) (l : Option Int) (h : Valid12 g) : Valid12 (loyG g src l) :=
  transfer_fresh_le _ _ (loyG_idz g src l) (loyG_fresh_le g src l) h
theorem dropCeased_valid (g : Game) (h : Valid12 g) : Valid12 (dropCeased g) :=
  ⟨fun o ho => h.1 o (List.mem_filter.mp ho).1, h.2.sublist ((List.filter_sublist).map _)⟩

theorem sacSelf_valid (g : Game) (src : Nat) (b : Bool) (h : Valid12 g) : Valid12 (sacSelf g src b) := by
  cases b
  · exact h
  · simp only [sacSelf]; split
    · exact h
    · split
      · exact h
      · exact dropCeased_valid _ (moveBf_valid _ _ _ h)

theorem retBf_valid (g : Game) (src : Nat) (h : Valid12 g) : Valid12 (retBf g src) := by
  simp only [retBf]; split
  · exact h
  · have h' := moveBf_valid g src .hand h
    exact ⟨fun o ho => h'.1 o (List.mem_filter.mp ho).1, h'.2.sublist ((List.filter_sublist).map _)⟩

theorem retAll_valid : ∀ (l : List Nat) (g : Game), Valid12 g → Valid12 (retAll g l)
  | [], _, h => h
  | i :: l, g, h => retAll_valid l _ (retBf_valid g i h)

theorem tapAll_valid (g : Game) (cs : List Nat) (h : Valid12 g) : Valid12 (tapAll g cs) := by
  induction cs generalizing g with
  | nil => exact h
  | cons i is ih => exact ih _ (setTap_valid _ _ _ h)

theorem moveActivationSource_valid (g : Game) (q : GO → Bool) (z : Zone)
    (h : Valid12 g) : Valid12 (moveActivationSource g q z) := by
  rcases moveActivationSource_cases g q z with same | moved | ⟨o, _, _, entered⟩
  · rwa [same]
  · rw [moved]; exact moveFirst_valid _ _ _ h
  · rw [entered]
    exact freshMove g.objs g.fresh o.p.id _
      ((entCopy_id _ _ _).trans rfl) h.1 h.2

/-- R30: discarding the source card as an activation cost keeps the game valid -/
theorem handAct_valid (abil m) (c : CS) (pl src k : Nat) (h : Valid12 c.ps.s.g) :
    Valid12 (handAct abil m c pl src k).ps.s.g := by
  rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
  · exact h
  · exact selfCost_ind (Valid12 ·) _ _ _ _ h
      (fun z => moveActivationSource_valid _ _ z h) h

/-- R30: the exhaust ledger entry changes no object -/
theorem crewRec_valid (g : Game) (src : Nat) (a : Ab) (cs : List Nat) (h : Valid12 g) : Valid12 (crewRec g src a cs) := by
  exact h

theorem exhMark_valid (g : Game) (pl src k : Nat) (b : Bool) (h : Valid12 g) : Valid12 (exhMark g pl src k b) := by
  cases b
  · exact h
  · exact h

/-- item 3 (R32): the generic cost part keeps the game valid -/
theorem xPay_valid (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) (h : Valid12 g) : Valid12 (xPay a pl src cs g) := by
  obtain ⟨f, e, hf⟩ := xPay_shape a pl src cs g; rw [e]
  exact transfer g _ (by simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, (hf o).1, (hf o).2.1]) rfl h

theorem sacAll_valid : ∀ (l : List Nat) (g : Game), Valid12 g → Valid12 (sacAll g l)
  | [], _, h => h
  | i :: l, g, h => sacAll_valid l _ (sacSelf_valid g i true h)

/-- 602 activating an ability (incl. tap cost) keeps the game valid -/
theorem activate_valid (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Valid12 c.ps.s.g) :
    Valid12 (activate abil m c pl src k cs).ps.s.g :=
by
  refine activate_ind abil m c pl src k cs (fun c' => Valid12 c'.ps.s.g) h (handAct_valid _ _ _ _ _ _ h) ?_
  intro a g0 p' hq
  obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
  have h0 : Valid12 { c.ps.s.g with pctr := f } := h
  show Valid12 (xPay a pl src cs (crewRec (exhMark (sacAll (sacSelf (loyG (tapAll (if a.tapC then setTap _ src true else if a.untapC then setTap _ src false else _) (crewCs a cs)) src a.loy) src a.sacC) (sacOs a cs)) pl src k a.once) src a cs))
  apply xPay_valid; apply crewRec_valid; apply exhMark_valid; apply sacAll_valid; apply sacSelf_valid; apply loyG_valid; split
  · exact tapAll_valid _ _ (setTap_valid _ _ _ h0)
  · split
    · exact tapAll_valid _ _ (setTap_valid _ _ _ h0)
    · exact tapAll_valid _ _ h0

/-- 605 mana abilities keep the game valid -/
theorem activateMana_valid (mab paying) (c : CS) (pl src k : Nat) (h : Valid12 c.ps.s.g) :
    Valid12 (activateMana mab paying c pl src k).ps.s.g := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only; split
  · exact setTap_valid _ _ _ h
  · exact h

/-! ## the SBA/trigger window and resolving the top of the stack -/

theorem sbaFix_pres {σ} (W : SBASys σ) (P : σ → Prop) (hp : ∀ s, P s → P (W.sba s)) :
    ∀ s, P s → P (sbaFix W s) := by
  intro s
  induction s using sbaFix.induct (W := W) with
  | case1 s h ih => intro hs; rw [sbaFix]; simp [h]; exact ih (hp s hs)
  | case2 s h => intro hs; rw [sbaFix]; simp [h]; exact hs

theorem wstep_valid (abil) (s : WG) (h : Valid12 s.g) : Valid12 (wstep abil s).g := by
  unfold wstep; split
  · exact ⟨step_valid _ h.1, step_valid₂ _ h.1 h.2⟩
  · exact h

theorem setPT_valid (pt) (g : Game) (h : Valid12 g) : Valid12 (setPT pt g) :=
  transfer g _ (by simp only [setPT, List.map_map]; rfl) rfl h

theorem setTY_valid (tf ty) (g : Game) (h : Valid12 g) : Valid12 (setTY tf ty g) :=
  transfer g _ (by simp only [setTY, List.map_map]; rfl) rfl h

theorem lay_valid (tf ty pt) (g : Game) (h : Valid12 g) : Valid12 (lay tf ty pt g) :=
  setPT_valid _ _ (setTY_valid _ _ _ h)

theorem window_valid (abil) (n active : Nat) (s : WG) (h : Valid12 s.g) :
    Valid12 (window (wsys abil) n active s).g := by
  unfold window
  exact lay_valid _ _ _ _ (sbaFix_pres (wsys abil).toSBASys (fun s => Valid12 s.g)
    (fun s hs => wstepL_pres abil (fun s => Valid12 s.g) (fun s h => setPT_valid s.pt s.g h)
      (fun s h => setTY_valid s.tyOf s.ty s.g h)
      (fun s h => wstep_valid abil s h) s hs) s h)

/-- resolution keeps validity, GIVEN every card effect does (the effect table is a parameter) -/
theorem resolveTopPrepared_valid (abil) (eff : (Nat × Nat) → WG → WG)
    (heff : ∀ x s, Valid12 s.g → Valid12 (eff x s).g) (n active : Nat) (s : WG) (h : Valid12 s.g) :
    Valid12 (resolveTopPrepared abil eff n active s).g := by
  unfold resolveTopPrepared; split
  · exact h
  · exact window_valid abil n active _ (heff _ _ h)

theorem resolveTop_valid (abil) (eff : (Nat × Nat) → WG → WG)
    (heff : ∀ x s, Valid12 s.g → Valid12 (eff x s).g) (n active : Nat) (s : WG)
    (h : Valid12 s.g) : Valid12 (resolveTop abil eff n active s).g := by
  unfold resolveTop resolveTopPrepared observeResolution
  split
  · exact h
  · rename_i key rest _
    apply window_valid
    refine transfer (eff key { s with stack := rest }).g _ ?_ rfl (heff _ _ h)
    simp only [syncSiegePending, resolutionTriggers, List.map_map]
    apply List.map_congr_left
    intro o _
    simp only [Function.comp_apply]
    unfold syncSiegePendingObject
    split <;> rfl

/-- passing priority (incl. resolving when all pass) keeps validity, given valid effects -/
theorem gpassPrepared_valid (t abil) (eff : (Nat × Nat) → WG → WG)
    (heff : ∀ x s, Valid12 s.g → Valid12 (eff x s).g) (p : PS) (h : Valid12 p.s.g) :
    Valid12 (gpassPrepared t abil eff p).s.g := by
  unfold gpassPrepared; split
  · exact h
  · split
    · exact h
    · exact resolveTopPrepared_valid abil eff heff _ _ _ h

/-! ## the effect language: every effect built from these instructions keeps the game valid -/

theorem gpass_valid (t abil) (eff : (Nat × Nat) → WG → WG)
    (heff : ∀ x s, Valid12 s.g → Valid12 (eff x s).g) (p : PS) (h : Valid12 p.s.g) :
    Valid12 (gpass t abil eff p).s.g := by
  unfold gpass gpassPrepared
  split
  · exact h
  · split
    · exact h
    · exact resolveTop_valid abil eff heff _ _ _ h

/-- 702.122a/611.2: a noncreature becomes a creature until end of turn (Flag.eotCre: cleanup 514.2
and leaving the battlefield 400.7 end it); something already a creature or a battle is unchanged -/
def animF (x : GO) : GO :=
  if x.p.creatureOrBattle then x else { x with p := ({ x.p with creatureOrBattle := true } : SB.Perm).setF SB.Flag.eotCre }

theorem animF_id (x : GO) : (animF x).p.id = x.p.id ∧ (animF x).zone = x.zone := by
  unfold animF; split <;> exact ⟨rfl, rfl⟩

theorem animF_keep (x : GO) : (animF x).p.ctrl = x.p.ctrl ∧ (animF x).owner = x.owner ∧ (animF x).token = x.token := by
  unfold animF; split <;> exact ⟨rfl, rfl, rfl⟩

/-- 302.6: a permanent that changes controller has not been under its new controller's
control continuously since their most recent turn began -/
def gainCtl (p : SB.Perm) (pl : Nat) : SB.Perm :=
  if p.ctrl == pl then p else (removeRingBearer { p with ctrl := pl }).setF SB.Flag.sick

@[simp] theorem gainCtl_id (p : SB.Perm) (pl : Nat) : (gainCtl p pl).id = p.id := by
  unfold gainCtl; split <;> rfl

theorem gainCtl_loses_ring_bearer (p : SB.Perm) (pl : Nat) (changed : p.ctrl ≠ pl) :
    (gainCtl p pl).des.contains .ringBearer = false := by
  simp [gainCtl, changed, SB.Perm.setF, removeRingBearer]

/-- GAPS 134: p becomes (on) / stops being (off) designation d; designations are a set
(701.15d etc.: becoming it again does nothing) -/
def desF (d : SB.Desig) (on : Bool) (p : SB.Perm) : SB.Perm :=
  if on then (if p.des.contains d then p else { p with des := d :: p.des }) else { p with des := p.des.filter (· != d) }

/-- desF changes nothing but the designation set -/
theorem desF_rest (d : SB.Desig) (on : Bool) (p : SB.Perm) : { desF d on p with des := p.des } = p := by
  unfold desF; split
  · split <;> rfl
  · rfl

@[simp] theorem desF_id (d : SB.Desig) (on : Bool) (p : SB.Perm) : (desF d on p).id = p.id := by
  unfold desF; split
  · split <;> rfl
  · rfl

@[simp] theorem desF_ctrl (d : SB.Desig) (on : Bool) (p : SB.Perm) : (desF d on p).ctrl = p.ctrl := by
  unfold desF; split
  · split <;> rfl
  · rfl

/-- an edit of bookkeeping only (effect lists, delayed triggers, choices, ...): cards, players and
the variant structure are untouched. The shared id and timestamp counter may advance. -/
def BookOnly (f : Game → Game) : Prop := ∀ g, (f g).objs = g.objs ∧ g.fresh ≤ (f g).fresh ∧ (f g).pls = g.pls ∧ (f g).outside = g.outside ∧
  ((f g).ctleffs, (f g).team, (f g).tshare, (f g).emp) = (g.ctleffs, g.team, g.tshare, g.emp)   -- R106 (GAPS 373): the variant structure (810/809.5) is never bookkeeping

theorem BookOnly.ctl {f : Game → Game} (hf : BookOnly f) (g : Game) : (f g).ctleffs = g.ctleffs := congrArg Prod.fst (hf g).2.2.2.2
theorem BookOnly.team {f : Game → Game} (hf : BookOnly f) (g : Game) : (f g).team = g.team := congrArg (fun x => x.2.1) (hf g).2.2.2.2
theorem BookOnly.tshare {f : Game → Game} (hf : BookOnly f) (g : Game) : (f g).tshare = g.tshare := congrArg (fun x => x.2.2.1) (hf g).2.2.2.2
theorem BookOnly.emp {f : Game → Game} (hf : BookOnly f) (g : Game) : (f g).emp = g.emp := congrArg (fun x => x.2.2.2) (hf g).2.2.2.2

/-- item 0 (12-09): an in-place change of objects that keeps what the loop invariants read about
every object: id, zone, token flag, owner and controller (counters, damage, tapped, attachment,
characteristics may change). Every invariant is proved once for all effects of this shape (EffI.gen). -/
def Kept (f : GO → GO) : Prop := ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone ∧ (f o).token = o.token ∧ (f o).owner = o.owner ∧ (f o).p.ctrl = o.p.ctrl

/-- item 0: the generic effect run: bookkeeping b, and each object changed in place by h (both read the game before the effect) -/
def genRun (h : Game → GO → GO) (b : Game → Game) (g : Game) : Game := { b g with objs := g.objs.map (h g) }

theorem genRun_idz (h : Game → GO → GO) (b : Game → Game) (hh : ∀ g, Kept (h g)) (g : Game) :
    (genRun h b g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [genRun, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (hh g o).1, (hh g o).2.1]

theorem genRun_frame (h : Game → GO → GO) (b : Game → Game) (hb : BookOnly b) (g : Game) :
    g.fresh ≤ (genRun h b g).fresh ∧ (genRun h b g).pls = g.pls ∧ (genRun h b g).outside = g.outside ∧
    (genRun h b g).ctleffs = g.ctleffs := ⟨(hb g).2.1, (hb g).2.2.1, (hb g).2.2.2.1, hb.ctl g⟩

/-- 603.10f (R40, GAPS 353): one `Event.lost` per player the effect newly makes lose (in range, in `who g`, not yet lost) -/
def loseEvs (who : Game → List Nat) (g : Game) : List Event :=
  ((List.range g.pls.length).filter (fun k => (who g).contains k && (g.pls[k]?.map (fun p => !p.lost)).getD false)).map Event.lost

/-- 104.2b/104.3e (R38, GAPS 352): an effect makes every player in `who g` lose the game (lost flag; objects, zones,
fresh ids untouched; a lost player leaves through the existing 800.4a machinery). R40: emits `loseEvs` (603.10f). -/
def loseRun (who : Game → List Nat) (g : Game) : Game :=
  { g with pls := (who g).foldl (fun ps pl => ps.modify pl fun p => { p with lost := true }) g.pls,
           sevs := g.sevs ++ loseEvs who g }

/-- every object after a generic effect is the in-place change of one before (same id, zone, token, owner, controller) -/
theorem genRun_mem (h : Game → GO → GO) (b : Game → Game) (g : Game) (o' : GO) (ho : o' ∈ (genRun h b g).objs) :
    ∃ o ∈ g.objs, o' = h g o := by
  simp only [genRun, List.mem_map] at ho; obtain ⟨o, hm, rfl⟩ := ho; exact ⟨o, hm, rfl⟩

/-- 400.4a: object o may be moved to zone z (instants/sorceries never onto the battlefield).
First conjunct so that for any other zone it reduces to `true && _` = `_`. -/
def nbf (z : Zone) (o : GO) : Bool := !(z == .battlefield && o.p.nonperm)

/-- R111: an object an effect can never move: a nontraditional card in the command zone (400.4b,
311.2/312.2/313.2/314.2/315.3: it remains there), or a token that has already left the
battlefield for a graveyard, exile or the command zone (111.8: it remains in its current zone until
the SBA; a token in a hand or library is not covered yet). Zone tests first, so a known zone reduces. -/
def fixd (o : GO) : Bool := (o.zone == .command && o.p.nontrad) || ((o.zone == .graveyard || o.zone == .exile || o.zone == .command) && o.token)

/-- R111: the effect movers' filter: 400.4a plus `fixd` -/
def nbfx (z : Zone) (o : GO) : Bool := nbf z o && !fixd o

/-- A command-deck card turned face down stays in command but receives
a new object ID (400.9). Other move instructions use the normal filter. -/
def canMoveCard (z : Zone) (o : GO) : Bool :=
  nbfx z o || (z == .command && o.zone == .command && !o.token &&
    (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon || o.p.ctype.testBit SB.CT.scheme))

@[simp] theorem canMoveCard_other (z : Zone) (o : GO) (notCommand : z ≠ .command) :
    canMoveCard z o = nbfx z o := by simp [canMoveCard, notCommand]

/-- 400.11b: the first card outside the game owned by pl with property q, and the rest -/
def pickOut (pl : Nat) (q : GO → Bool) : List GO → Option (GO × List GO)
  | [] => none
  | c :: cs => if c.owner == pl && q c then some (c, cs) else (pickOut pl q cs).map (fun r => (r.1, c :: r.2))

/-- 400.7/400.11b: a card brought into the game is a new object (fresh id), owned and controlled by pl -/
def newOut (c : GO) (pl : Nat) (z : Zone) (n : Nat) : GO :=
  { zone := z, owner := pl, p := ({ c.p with id := n, ctrl := pl, ts := n }).reborn
    nrm := c.nrm, alt := c.alt, lay := c.lay, cmdr := c.cmdr }

theorem newOut_card_data (c : GO) (pl : Nat) (z : Zone) (n : Nat) :
    let moved := newOut c pl z n
    moved.nrm = c.nrm ∧ moved.alt = c.alt ∧ moved.lay = c.lay ∧ moved.cmdr = c.cmdr :=
  ⟨rfl, rfl, rfl, rfl⟩

def finishOutsideEntry (g : Game) (pl : Nat) (z : Zone) (source : GO) (rest : List GO) : Game :=
  let card := newOut source pl z g.fresh
  let event := Event.zone source.p.id g.fresh .outside z
  { g with outside := rest, objs := g.objs ++ [card], fresh := g.fresh + 1,
           evs := g.evs ++ [event],
           ext := if z = .graveyard then descentExt g.tbase g.cleanups g.ext [card] [event] else g.ext }

def dungeonOutsideTag : Nat := 203

/-- 309.2d: an outside dungeon may enter only through the venture action,
under its owner's control in the command zone. -/
def dungeonOutsideAllowed (g : Game) (player : Nat) (dest : Zone) (card : GO) : Bool :=
  !card.p.ctype.testBit SB.CT.dungeon ||
    (dest == .command && (g.ext dungeonOutsideTag).contains [(player : Int), (card.p.id : Int)])

theorem dungeonOutsideAllowed_needs_permission (g : Game) (player : Nat) (dest : Zone) (card : GO)
    (dungeon : card.p.ctype.testBit SB.CT.dungeon = true) :
    dungeonOutsideAllowed g player dest card =
      (dest == .command && (g.ext dungeonOutsideTag).contains [(player : Int), (card.p.id : Int)]) := by
  simp [dungeonOutsideAllowed, dungeon]

/-- 400.11b, 701.48a (learn), wishes, 702.139 companion: put a card pl owns from outside the game
into zone z (any zone but the stack and outside itself; onto the battlefield as a new permanent,
summoning sick like every entering permanent (reborn), never an instant/sorcery, 400.4a). The
zone-change event (.zone old new .outside z) is what triggers see (603.6a, ETB triggers). -/
def bringOut (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : Game :=
  if z = .stack ∨ z = .outside then g else
  match pickOut pl (fun c => nbf z c && q c && dungeonOutsideAllowed g pl z c) g.outside with
  | none => g
  | some r => finishOutsideEntry g pl z r.1 r.2

theorem pickOut_sub (pl : Nat) (q : GO → Bool) : ∀ (l : List GO) (r : GO × List GO), pickOut pl q l = some r → r.1 ∈ l ∧ r.2.Sublist l
  | [], r, h => by simp [pickOut] at h
  | c :: cs, r, h => by
      unfold pickOut at h; split at h
      · cases h; exact ⟨List.mem_cons_self .., List.sublist_cons_self _ _⟩
      · cases e : pickOut pl q cs with
        | none => rw [e] at h; cases h
        | some r' =>
          rw [e] at h; cases h
          have := pickOut_sub pl q cs r' e
          exact ⟨List.mem_cons_of_mem _ this.1, this.2.cons_cons _⟩

theorem bringOut_cases (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) :
    bringOut g pl q z = g ∨ ∃ c rest, z ≠ .stack ∧ z ≠ .outside ∧ c ∈ g.outside ∧ rest.Sublist g.outside ∧
      bringOut g pl q z = finishOutsideEntry g pl z c rest := by
  unfold bringOut; split
  · exact .inl rfl
  · rename_i hz
    split
    · exact .inl rfl
    · rename_i r hr
      have := pickOut_sub pl _ _ r hr
      exact .inr ⟨r.1, r.2, fun h => hz (.inl h), fun h => hz (.inr h), this.1, this.2, rfl⟩

/-- 114.1/114.2/408.2 (R19): the object of the emblem player pl gets when the next free id is
`id`: in the command zone, owned and controlled by pl, no characteristics (114.3) -/
def emblemNew (pl id : Nat) : GO :=
  { zone := .command, owner := pl, emblem := true,
    p := { id := id, ctrl := pl, tough := 0, damage := 0, dt := false, legend := false, name := 0 } }

/-- 114.1 (R19): "pl gets an emblem" on the game: one new object, no event (HOLES-FILLED 63) -/
def emblemG (g : Game) (pl : Nat) : Game :=
  { g with objs := g.objs ++ [emblemNew pl g.fresh], fresh := g.fresh + 1 }

/-- 121.4/704.5b (R25, GAPS 323): an effect draw from an empty library flags the attempted draw
(as the turn draw drawG does); nothing else changes -/
def drewG (g : Game) (pl : Nat) : Game :=
  { g with pls := g.pls.modify pl fun p => { p with drewEmpty := true } }

/-- 108.2: an object represented by a card is neither a token, a copy, nor an emblem. -/
def _root_.CR.CardWords.isCard (o : GO) : Bool := !o.token && !o.copy && !o.emblem

/-- 707.12 / 709.3c: copy the card in its current zone under a fresh
identity. The normal profile and each alternative profile remain distinct. -/
def castableCardCopy (g : Game) (player : Nat) (source : GO) : GO :=
  let printed := (nrmP source source.p).reborn
  { source with
    owner := player
    copy := true
    cvo := none
    cmdr := none
    rgn := []
    p := { printed with id := g.fresh, ctrl := player, ts := g.fresh } }

def offerFreeCardCopy (g : Game) (player source : Nat) : Option Game := do
  let original ← objById g source
  if CardWords.isCard original && !original.p.nontrad && liveP g player &&
      original.zone != .stack && original.zone != .battlefield &&
      original.zone != .phased && original.zone != .outside then
    some { g with
      objs := g.objs ++ [castableCardCopy g player original]
      fresh := g.fresh + 1
      fcast := g.fcast ++ [(player, g.fresh, none)] }
  else none

def offerFreeCopyRun (g : Game) (player source : Nat) : Game :=
  (offerFreeCardCopy g player source).getD g

theorem offerFreeCopyRun_cases (g : Game) (player source : Nat) :
    offerFreeCopyRun g player source = g ∨
      ∃ original, (original.zone ≠ .stack ∧ original.zone ≠ .outside) ∧
        offerFreeCopyRun g player source =
          { g with objs := g.objs ++ [castableCardCopy g player original]
                   fresh := g.fresh + 1
                   fcast := g.fcast ++ [(player, g.fresh, none)] } := by
  unfold offerFreeCopyRun offerFreeCardCopy
  cases found : objById g source with
  | none => simp
  | some original =>
    dsimp
    split
    · rename_i allowed
      simp only [Bool.and_eq_true, bne_iff_ne] at allowed
      exact .inr ⟨original, ⟨allowed.1.1.1.2, allowed.2⟩, rfl⟩
    · exact .inl rfl

inductive EffI where
  | prims (src : Nat) (ps : List Prim)
  | primsK (src : Nat) (ps : List Prim)   -- R8 core item 5 (120.3, 702.2 deathtouch, 702.15 lifelink, 702.80 wither, 702.90 infect): card-effect damage with its source's keywords (DmgLoop.primD, source read once: DmgResult.srcOf, last known information when gone)
  | leave (t : Nat) (z : Zone)                  -- destroy/exile/bounce/sacrifice core
  | token (p : SB.Perm)
  | tokenOf (pick : Game → Option SB.Perm)   -- 701.36a populate, 707.2 (R30, GAPS 329): create a token whose profile is read from the game as the effect resolves (none = nothing)
  | first (q : GO → Bool) (z : Zone)            -- mill / discard / tutor-to-zone
  | move (t : Nat) (z : Zone)                    -- 400.7: (target) card t, in any zone but the stack, to zone z
  | tap (t : Nat) (on : Bool)
  | control (t pl : Nat)                         -- gain control of a permanent
  | animate (t : Nat)                            -- 702.122a/611.2: "t becomes a creature until end of turn" (crew)
  | typeC (t : Nat) (st : Bool) (c : Nat) (cr : Bool) (sb : List Nat) (eot : Bool) (pt : Option (Int × Int) := none) (drop : Nat → Bool := fun _ => false)   -- drop: subtypes it removes first; 611.2/613.1d (+613.4b base P/T, Game.pteffs): t becomes (st) / also is the given types (Game.teffs); eot: until end of turn (514.2)
  | fromOut (pl : Nat) (q : GO → Bool) (z : Zone)   -- 400.11b: pl puts a card they own with property q from outside the game into z (701.48a learn, wishes)
  | joinAtk (t : Nat) (k n : Nat)   -- 508.4: t is put onto the battlefield attacking (k 0 player n, 1 planeswalker n, 2 battle n); combat picks it up (GameValidStack.absorb)
  | desig (t : Nat) (d : SB.Desig) (on : Bool)   -- GAPS 134: permanent t becomes (on) / is no longer (off) designated d (701.15b, 701.37b, 701.60, ...)
  | book (f : Game → Game) (hf : BookOnly f)   -- generic bookkeeping effect: new rule features add one of these in a leaf file, no core edit
  | gen (h : Game → GO → GO) (b : Game → Game) (hh : ∀ g, Kept (h g)) (hb : BookOnly b)   -- GENERIC EFFECT (item 0, 12-09): in-place object change h (Kept) + bookkeeping b; every loop invariant is proved once for all of them; a new effect = a leaf module giving h, b and the two proofs. Untargeted: an effect that targets checks legality itself (or uses prims)
  | lose (who : Game → List Nat)   -- 104.2b/104.3e (R38, GAPS 352): every player in who g loses the game (loseRun)
  | delay (src ctl k : Nat) (o : DOpt) (pat : Event → Bool)   -- 603.7a: create a delayed triggered ability (src's k-th triggered ability, controlled by ctl)
  | attach (a t : Nat)                           -- 701.3a: attach permanent a to permanent t (303.4j: illegal = nothing)
  | attachP (a q : Nat)                          -- 303.4/701.3a: attach Aura a to player q (enchant player only)
  | putOnto (t h : Nat)                         -- 303.4f/g, 301.5e: put card t onto the battlefield attached to h
  | putOntoC (t : Nat)                          -- 303.4f: put Aura card t onto the battlefield; its controller chooses the host (Game.hostC)
  | under (e : EffI) (pl : Nat)                  -- 110.2a: "... under pl's control": the object e creates is pl's
  | bind (e : EffI) (k : Nat → EffI)           -- 400.7 + 610.3 "that card": k gets the new id of what e moved/created
  | seq (a b : EffI)
  | destroy (t : Nat) (rz : Zone → Zone := id)   -- rz: 614.6 "instead" zone replacement of the graveyard destination (EffI.replZ; id = none); 701.8a/702.12b/122.1c/122.1h: destroy permanent t (Gm.destroy: indestructible stops it, a shield counter replaces it, a finality counter exiles it)
  | sacrifice (t : Nat) (rz : Zone → Zone := id)   -- rz as for destroy; 701.21a/122.1h: permanent t is sacrificed (graveyard, exile with a finality counter; indestructible and shield do not stop it)
  | bottom (pl : Nat) (q : GO → Bool)   -- 401.4: pl's library cards with q go to the bottom, in the random order Game.rnd
  | arrange (pl : Nat) (q : Game → GO → Bool) (top : Bool) (key : Game → Nat → Nat)
      (depth : Nat := 0)   -- order selected library cards at the bottom or after depth unselected library cards
  | choose (pl k : Nat) (imp : Bool) (d n : Nat) (feas : Game → Nat → Bool) (opts : Nat → EffI)   -- 608.2d: pl chooses one of n options (choice key k) while the effect resolves; feas = possible now; imp = may pick an impossible one (701.55b); d = option when none is possible
  | prepareCopy (source : Nat) (profile : Game → GO → Option SB.Perm)
  | offerCopy (player source : Nat)
  | emblem (pl : Nat)   -- 114.1 (R19): pl gets an emblem (emblemG: a new command-zone object, no event)
  | look (r : Game → Nat) (k : Nat → EffI)   -- R13: read a number from the game as the effect resolves and go on with k: 706 a die result (Game.dieO), 705 a flip (Game.coinO), 607.2 the linked-ability ledger (Game.links)
  | lookToken (r : Game → Option SB.Perm) (k : Option SB.Perm → EffI)
  | draw (pl : Nat)   -- 121.1/121.4 (R25, GAPS 323): pl draws a card in an effect; empty library = 704.5b flag (drewG)


/-- Discard through the usual move replacement machinery, then check
whether the selected card reached the graveyard before writing a receipt. -/
def discardEffect (player id : Nat) (destination : Zone := .graveyard) : EffI :=
  .look (·.evs.length) fun start =>
    .seq (.first (fun o => o.p.id == id && isZ .hand player o) destination)
      (.book (fun g => recordDiscardAt start g player id)
        (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

/-- Attribute the selected entry counter kind to the indicated player
for one battlefield move. Clearing the choice also covers a move
covered by a replacement that does not enter the battlefield. -/
def entryMoveWithCounterPlacer (card player : Nat) (kind : Int) : EffI :=
  .look (·.fresh) fun new =>
    let row : List Int := [new, kind, player]
    let choose (g : Game) : Game := { g with ext := fun tag =>
      if tag = entryCounterChoiceTag then row :: g.ext tag else g.ext tag }
    let clear (g : Game) : Game := { g with ext := fun tag =>
      if tag = entryCounterChoiceTag then (g.ext tag).erase row else g.ext tag }
    .seq (.book choose (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
      (.seq (.move card .battlefield) (.book clear (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))

end CR.GameValid

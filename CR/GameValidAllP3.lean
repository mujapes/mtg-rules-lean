import CR.GameValidStack
import CR.GameLand
import CR.DayNightPrev
import CR.Divide
import CR.Dig
import CR.GameValidAllP1
import CR.GameValidAllP2
import CR.StickerClock
import CR.KwCompleatedLoop
-- part 3 of CR.GameValidAll (lines 551-817 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack

theorem toBf_v6 (s : WG) (o : GO) (h6 : Valid₆ s) : Valid₆ { s with g := toBf s.g o } := by
  intro x hx hxz
  unfold toBf at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h6 x hx hxz
  · cases hxz

/-- R9 (item C, 614.1c / 614.12 / 616.1b): the entry modifications the one replacement step gives a land's
move from the hand to the battlefield (no row: none) -/
def landMods (g : Game) (i : Nat) (origin : Zone := .hand) : ReplOne.EntM :=
  match ReplGame.replG g (.move i origin .battlefield {}) with
  | some (.move _ _ .battlefield m) => m
  | _ => {}

/-- the store after the land entered: the entry record is the game's again; "enters under player pl's
control" (616.1b) is a layer-2 row for the new object (as for a resolving spell, ReplStack.fin) -/
def landExt (g0 : Game) (m : ReplOne.EntM) (g : Game) : Nat → List (List Int) :=
  fun k => if k = 91 then g0.ext 91 else if 0 < m.ctl then (ReplGame.ctlRow g0.fresh (m.ctl - 1) g).ext k else g.ext k

/-- R9 (item C, 614.6 / 305.1): where the land played goes after the one step (a row may send it elsewhere; the
stack or outside the game are not applied, OWN CALL as for the cleanup discard) -/
def landDest (g : Game) (i : Nat) (origin : Zone := .hand) : Zone :=
  match ReplGame.moveDest g i origin .battlefield with
  | some z => if z = .stack ∨ z = .outside then .battlefield else z
  | none => .battlefield

theorem landDest_ns (g : Game) (i : Nat) (origin : Zone := .hand) :
    landDest g i origin ≠ .stack ∧ landDest g i origin ≠ .outside := by
  unfold landDest; split
  · split <;> simp_all
  · simp

/-- the land sent elsewhere: the plain move of the hand card (EffI.first to a zone that is not the battlefield,
the stack or outside the game) -/
theorem first_run_other (q : GO → Bool) (z : Zone) (g : Game) (hz : z ≠ .battlefield) (hs : z ≠ .stack) (ho : z ≠ .outside) :
    let query := fun o : GO => o.zone != .stack && (nbfx z o && q o)
    (EffI.first q z).run g = StickerClock.renewSelected query z g (moveFirst query z g) := by
  simp only [EffI.run]; rw [if_neg (fun h => h.elim hs ho), entZ_other _ _ _ hz]

/-- A modal card in a graveyard has its front face's abilities even
when a different face has been proposed for play. -/
def graveAbilityName (o : GO) : Nat :=
  if o.lay == Lay.mdfc then (o.nrm.getD o.p).name else o.p.name

/-- Play a land from hand, from the graveyard under Mayhem, or from
exile using the primary characteristics of a resolved Adventure. -/
def findPlayableLand (R : Rules) (g : Game) (pl i : Nat) : Option GO :=
  (findHand g pl i).orElse fun _ =>
    g.objs.find? fun o =>
      o.p.id == i &&
        ((o.zone == .graveyard && o.owner == pl &&
          R.mayhem (graveAbilityName o) == some none && wasDiscardedThisTurn g pl i) ||
        (o.zone == .exile && decide (pl < R.table.n) && adventureFor g pl i && adventureFront o))

@[simp] theorem findPlayableLand_of_hand (R : Rules) (g : Game) (pl i : Nat) (o : GO)
    (found : findHand g pl i = some o) : findPlayableLand R g pl i = some o := by
  simp [findPlayableLand, found]

theorem findPlayableLand_loc (R : Rules) (g : Game) (pl i : Nat) (o : GO)
    (found : findPlayableLand R g pl i = some o) :
    o ∈ g.objs ∧ (o.zone = .hand ∨ o.zone = .graveyard ∨ o.zone = .exile) := by
  unfold findPlayableLand at found
  cases hand : findHand g pl i with
  | some card =>
    have equal : card = o := by simpa [hand] using found
    subst card
    have loc := List.find?_some hand
    simp only [Bool.and_eq_true, beq_iff_eq] at loc
    exact ⟨List.mem_of_find?_eq_some hand, Or.inl loc.1.2⟩
  | none =>
    simp [hand] at found
    have loc := List.find?_some found
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at loc
    exact ⟨List.mem_of_find?_eq_some found,
      Or.inr (loc.2.elim (fun grave => .inl grave.1.1.1) (fun exile => .inr exile.1.1.1))⟩

theorem findPlayableLand_exile_seat (R : Rules) (g : Game) (pl i : Nat) (o : GO)
    (found : findPlayableLand R g pl i = some o) (exiled : o.zone = .exile) :
    pl < R.table.n := by
  unfold findPlayableLand at found
  cases hand : findHand g pl i with
  | some card =>
    have equal : card = o := by simpa [hand] using found
    subst card
    have loc := List.find?_some hand
    simp [exiled] at loc
  | none =>
    simp [hand] at found
    have loc := List.find?_some found
    simp [exiled] at loc
    exact loc.2.1.1

/-- The player using an Adventure permission controls the land even
if another player owns the exiled card. -/
def landEntryObject (player : Nat) (o : GO) : GO :=
  let p := o.p.setF SB.Flag.sick
  if o.zone == .exile then { o with p := { p with ctrl := player } }
  else { o with p }

@[simp] theorem landEntryObject_id (player : Nat) (o : GO) :
    (landEntryObject player o).p.id = o.p.id := by
  unfold landEntryObject
  split <;> rfl

/-- 305.1: a played land gets a new battlefield identity without using the stack. -/
def landC (R : Rules) (c : CS) (pl i : Nat) : CS :=
  match findPlayableLand R c.ps.s.g pl i with
  | none => c
  | some o =>
    -- 302.6: the new permanent has not been under its controller's control since the turn began
    if R.isLand o.p.name then
    if landDest c.ps.s.g o.p.id o.zone ≠ .battlefield then   -- R9 (item C, 614.6): a row sends the played land elsewhere: it goes there (the land was still played)
      { c with ps := { c.ps with s := { c.ps.s with g := { (EffI.first (fun x => x.p.id == o.p.id && isZ o.zone (holderOf o) x) (landDest c.ps.s.g o.p.id o.zone)).run c.ps.s.g with tlands := c.ps.s.g.tlands + 1, landSeats := pl :: c.ps.s.g.landSeats } }, passes := 0 } }
    else { c with ps := { c.ps with s := { c.ps.s with g := { toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o) with tlands := c.ps.s.g.tlands + 1, landSeats := pl :: c.ps.s.g.landSeats, ext := landExt c.ps.s.g (landMods c.ps.s.g o.p.id o.zone) (toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o)) } }, passes := 0 } }   -- R9 (item C): the land enters as the one step's rows say (tapped, counters: entry record; control: layer-2 row)
    else c

#guard
  let front : SB.Perm :=
    { id := 2, name := 1, ctrl := 1, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 2 ^ SB.CT.land }
  let inset := { front with name := 2, ctype := 2 ^ SB.CT.sorcery }
  let card : GO :=
    { zone := .stack, p := inset, owner := 0, nrm := some front, alt := [inset], lay := Lay.adventure }
  let start : WG := { g := { objs := [card], pls := [], fresh := 3 }, stack := [(2, 0)] }
  let resolved := effF (fun _ => (.prims 0 [], none, none)) (fun _ => .graveyard) (2, 0) start
  let priority : PS := { s := resolved, active := 1, holder := 1, passes := 0 }
  let casting : CS := { ps := priority, pools := [{}, {}] }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => []
      main := true, isLand := (· == 1) }
  let played := (landC rules casting 1 3).ps.s.g
  let refused := (landC rules casting 0 3).ps.s.g
  (objById played 4).any (fun o => onBf o && o.p.ctrl == 1 && o.owner == 0) &&
    !adventureFor played 1 4 && played.tlands == 1 && refused.fresh == 4

/-- Collect land-play events before the priority window, just as for
the zone events of other special actions. -/
def landReady (R : Rules) (cc : CC) (player i : Nat) : CC :=
  trigC R.abil R.tmore R.tonce cc.c.ps.s.g { cc with c := landC R cc.c player i }

/-- the land play changes only the game record (and passes): every other field of the window state stays -/
theorem landC_cases (R : Rules) (c : CS) (pl i : Nat) :
    landC R c pl i = c ∨ ∃ g', landC R c pl i = { c with ps := { c.ps with s := { c.ps.s with g := g' }, passes := 0 } } := by
  unfold landC; split
  · exact .inl rfl
  · split
    · split
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

theorem landC_prio (R : Rules) (c : CS) (pl i : Nat) (h : PrioOK R.table.n c) : PrioOK R.table.n (landC R c pl i) := by
  unfold landC; split
  · exact h
  · split
    · split <;> exact ⟨h.1, h.2.1, R.table.hn⟩
    · exact h

/-! ## 608.2g free casts not taken -/

def resolutionCastCostTag : Nat := 204

def paidResolutionFallback (g : Game) (player card : Nat) : Bool :=
  (g.ext resolutionCastCostTag).any fun row =>
    row.take 2 == [Int.ofNat player, Int.ofNat card]

def castFallbackZone (z : Zone) : Prop := z ≠ .stack ∧ z ≠ .battlefield ∧ z ≠ .outside

instance (z : Zone) : Decidable (castFallbackZone z) := by
  unfold castFallbackZone
  infer_instance

/-- Resolve a battlefield redirect of the fallback through normal entry handling. -/
def castFallbackEnter (g : Game) (o : GO) (mods : ReplOne.EntM) : Game :=
  ReplStack.fin g mods (toBf (ReplStack.hookG g o.p.id mods) o)

theorem castFallbackEnter_fields (g : Game) (o : GO) (mods : ReplOne.EntM) :
    (castFallbackEnter g o mods).outside = g.outside ∧
      (castFallbackEnter g o mods).ctleffs = g.ctleffs ∧
      ((castFallbackEnter g o mods).team, (castFallbackEnter g o mods).tshare,
        (castFallbackEnter g o mods).emp) = (g.team, g.tshare, g.emp) ∧
      (castFallbackEnter g o mods).pls = g.pls := by
  obtain ⟨ext, h⟩ := ReplStack.fin_eq g mods (toBf (ReplStack.hookG g o.p.id mods) o)
  unfold castFallbackEnter
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem castFallbackEnter_inv (s : WG) (o : GO) (mods : ReplOne.EntM)
    (offStack : o.zone ≠ .stack) (present : o ∈ s.g.objs)
    (h12 : Valid12 s.g) (hw : WinOK s) (ht : TokensOnBf s.g) (h6 : Valid₆ s) :
    Valid12 (castFallbackEnter s.g o mods) ∧ WinOK { s with g := castFallbackEnter s.g o mods } ∧
      TokensOnBf (castFallbackEnter s.g o mods) ∧ Valid₆ { s with g := castFallbackEnter s.g o mods } := by
  let hooked := ReplStack.hookG s.g o.p.id mods
  let before := { s with g := hooked }
  obtain ⟨ext, finish⟩ := ReplStack.fin_eq s.g mods (toBf hooked o)
  unfold castFallbackEnter
  change Valid12 (ReplStack.fin s.g mods (toBf hooked o)) ∧ _
  rw [finish]
  exact ⟨freshMove hooked.objs hooked.fresh o.p.id _
      ((entCopy_id _ _ _).trans (entO_id _ _ _ _)) h12.1 h12.2,
    ⟨toBf_valid4 before o o offStack present rfl h12.2 hw.1,
      toBf_valid5 hooked o hw.2.1, hw.2.2⟩,
    toBf_tokens hooked o ht, toBf_v6 before o h6⟩

/-- A paid casting window proposes its fallback move to the replacement
engine. Free-cast fallbacks retain their existing move operation. -/
def castFallback (g : Game) (player : Nat) (o : GO) (z : Zone) : Game :=
  if paidResolutionFallback g player o.p.id then
    let event := ReplOne.REv.move o.p.id o.zone z {}
    let updated := { g with ext := (ReplGame.wbG (ReplGame.traceG g event) g).ext }
    match ReplGame.replG g event with
    | some (.move id _ dest mods) =>
      if id ≠ o.p.id then updated
      else if dest = .battlefield then
        if canMoveCard dest o then castFallbackEnter updated o mods else updated
      else if castFallbackZone dest then moveTo updated o dest else updated
    | _ => updated
  else moveTo g o z

/-- 608.2g: if the offered spell was not cast, apply the named fallback
to the same object if it is still in a zone it could be cast from. -/
def dropOne (g : Game) (f : Nat × Nat × Option Zone) : Game :=
  match f.2.2 with
  | none => g
  | some z =>
    if z = .stack ∨ z = .battlefield ∨ z = .outside then g else
    match g.objs.find? (fun o => o.p.id == f.2.1 && o.zone != .stack && (o.zone != .battlefield && o.zone != .phased)) with
    | none => g
    | some o => castFallback g f.1 o z

theorem castFallback_cases (g : Game) (player : Nat) (o : GO) (z : Zone)
    (legal : castFallbackZone z) :
    ∃ ext : Nat → List (List Int), (∀ tag, tag ≠ ReplGame.rTag → ext tag = g.ext tag) ∧
      (castFallback g player o z = { g with ext := ext } ∨
        (∃ dest, castFallbackZone dest ∧
          castFallback g player o z = moveTo { g with ext := ext } o dest) ∨
        (∃ mods, castFallback g player o z = castFallbackEnter { g with ext := ext } o mods)) := by
  unfold castFallback
  split
  · refine ⟨(ReplGame.wbG (ReplGame.traceG g (.move o.p.id o.zone z {})) g).ext, ?_, ?_⟩
    · intro tag different
      unfold ReplGame.wbG
      split
      · rfl
      · simp [different]
    · dsimp only
      split
      · split
        · exact .inl rfl
        · split
          · split
            · exact .inr (.inr ⟨_, rfl⟩)
            · exact .inl rfl
          · split
            · exact .inr (.inl ⟨_, ‹castFallbackZone _›, rfl⟩)
            · exact .inl rfl
      · exact .inl rfl
  · exact ⟨g.ext, fun _ _ => rfl, .inr (.inl ⟨z, legal, rfl⟩)⟩

theorem dropOne_fields (g : Game) (f : Nat × Nat × Option Zone) :
    (dropOne g f).outside = g.outside ∧ (dropOne g f).ctleffs = g.ctleffs ∧
      ((dropOne g f).team, (dropOne g f).tshare, (dropOne g f).emp) = (g.team, g.tshare, g.emp) ∧ (dropOne g f).pls = g.pls := by
  unfold dropOne
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i z _
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · rename_i legal
      simp only [not_or] at legal
      split
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, result⟩ := castFallback_cases g f.1 _ z legal
        rcases result with equal | ⟨_, _, equal⟩ | ⟨mods, equal⟩
        · rw [equal]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [equal]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [equal]; exact castFallbackEnter_fields _ _ mods

/-- the free-cast window closes: every permission not used ends (fallbacks applied) -/
def dropG (g : Game) : Game :=
  let after := g.fcast.foldl dropOne g
  { after with fcast := [], ext := fun tag =>
    if tag = resolutionCastCostTag then []
    else if tag = anyTypeCastTag then
      (after.ext tag).filter fun row => match row with | [_, _, 0] => false | _ => true
    else after.ext tag }

def dropC (c : CS) : CS := { c with ps := { c.ps with s := { c.ps.s with g := dropG c.ps.s.g } } }

theorem dropOne_inv (s : WG) (f : Nat × Nat × Option Zone) (h12 : Valid12 s.g) (hw : WinOK s) (ht : TokensOnBf s.g)
    (h6 : Valid₆ s) :
    Valid12 (dropOne s.g f) ∧ WinOK { s with g := dropOne s.g f } ∧ TokensOnBf (dropOne s.g f) ∧
      Valid₆ { s with g := dropOne s.g f } := by
  unfold dropOne; split
  · exact ⟨h12, hw, ht, h6⟩
  · rename_i z _
    split
    · exact ⟨h12, hw, ht, h6⟩
    · rename_i hz
      simp only [not_or] at hz
      split
      · exact ⟨h12, hw, ht, h6⟩
      · rename_i o ho
        have hm := find_mem _ _ _ ho
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm
        obtain ⟨hmem, ⟨_, hzs⟩, hzb, hzp⟩ := hm
        have htok : o.token = false := by
          cases e : o.token
          · rfl
          · exact absurd (ht o hmem e) (fun e' => e'.elim hzb hzp)
        obtain ⟨ext, _, outcome⟩ := castFallback_cases s.g f.1 o z ⟨hz.1, hz.2.1, hz.2.2⟩
        rcases outcome with equal | ⟨dest, allowed, equal⟩ | ⟨mods, equal⟩
        · rw [equal]
          exact ⟨h12, hw, ht, h6⟩
        · rw [equal]
          let updated := { s.g with ext := ext }
          refine ⟨moveTo_valid updated _ _ h12, ⟨?_, ?_, hw.2.2⟩, ?_, ?_⟩
          · intro x hx hs
            obtain ⟨y, hy, hid, hyz⟩ := hw.1 x hx hs
            refine ⟨y, ?_, hid, hyz⟩
            show y ∈ (moveTo updated o dest).objs
            unfold moveTo
            apply survive _ _ _ _ hy
            intro e
            have hne : y ≠ o := by intro h; rw [h] at hyz; exact hzs hyz
            exact hne (inj_of_nodup _ h12.2 y o hy hmem e)
          · intro x hx
            unfold moveTo at hx
            simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
            rcases hx with ⟨hx, _⟩ | rfl
            · exact hw.2.1 x hx
            · exact ⟨fun _ => htok, allowed.2.2⟩
          · intro x hx hxt
            unfold moveTo at hx
            simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
            rcases hx with ⟨hx, _⟩ | rfl
            · exact ht x hx hxt
            · simp [htok] at hxt
          · intro x hx hxz
            unfold moveTo at hx
            simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
            rcases hx with ⟨hx, _⟩ | rfl
            · exact h6 x hx hxz
            · exact absurd hxz allowed.1
        · rw [equal]
          exact castFallbackEnter_inv { s with g := { s.g with ext := ext } } o mods hzs hmem h12 hw ht h6

theorem dropFold_inv : ∀ (fs : List (Nat × Nat × Option Zone)) (s : WG), Valid12 s.g → WinOK s → TokensOnBf s.g → Valid₆ s →
    Valid12 (fs.foldl dropOne s.g) ∧ WinOK { s with g := fs.foldl dropOne s.g } ∧ TokensOnBf (fs.foldl dropOne s.g) ∧
      Valid₆ { s with g := fs.foldl dropOne s.g }
  | [], _, h12, hw, ht, h6 => ⟨h12, hw, ht, h6⟩
  | f :: fs, s, h12, hw, ht, h6 =>
    have r := dropOne_inv s f h12 hw ht h6
    dropFold_inv fs { s with g := dropOne s.g f } r.1 r.2.1 r.2.2.1 r.2.2.2

theorem dropC_ok (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) : Inv (dropC c) ∧ Valid₆ (dropC c).ps.s := by
  have r := dropFold_inv c.ps.s.g.fcast c.ps.s h.1 h.2.1 h.2.2 h6
  exact ⟨⟨⟨r.1.1, r.1.2⟩, ⟨r.2.1.1, fun o ho => r.2.1.2.1 o ho, r.2.1.2.2⟩, r.2.2.1⟩, fun o ho => r.2.2.2 o ho⟩

theorem dropC_prio (n : Nat) (c : CS) (h : PrioOK n c) : PrioOK n (dropC c) := h

/-- THEOREM (608.2g): when the window closes no free-cast permission is left -/
theorem dropC_fcast (c : CS) : (dropC c).ps.s.g.fcast = [] := rfl

/-- 305.2: one land per turn, plus one more for each extra drop granted by permanents the
player controls (e.g. "you may play an additional land on each of your turns") -/
def landsAllowed (R : Rules) (g : Game) (pl : Nat) : Nat :=
  1 + R.extraP pl + ((g.objs.filter fun o => onBf o && o.p.ctrl == pl).map fun o => R.extraLands o.p.name).sum

/-- A land input names a card. Find the active teammate whose hand contains it. -/
def landActor (R : Rules) (s : FC) (i : Nat) : Nat :=
  let g := s.cc.c.ps.s.g
  let ap := s.pos.active
  if !teamTurns g || (findPlayableLand R g ap i).isSome then ap
  else ((drawStepSeats ap g).find? (fun seat => (findPlayableLand R g seat i).isSome)).getD ap

def landOrigin (R : Rules) (s : FC) (i : Nat) : Zone :=
  ((findPlayableLand R s.cc.c.ps.s.g (landActor R s i) i).map (·.zone)).getD .hand

/-- 805.4c: a teammate's land play does not spend this player's land play. -/
def landUses (g : Game) (pl : Nat) : Nat :=
  if teamTurns g then g.landSeats.count pl else g.tlands

def activeLandPriority (s : FC) : Bool :=
  seatAllowed s.cc.c.ps.s.g s.pos.active s.cc.c.ps.holder

/-- 305.1/305.2 / 805.4c: each active teammate has their own land plays. -/
def mayLandF (R : Rules) (s : FC) (i : Nat) : Bool :=
  let g := s.cc.c.ps.s.g
  let pl := landActor R s i
  (s.pos.step == .main1 || s.pos.step == .main2) && activeLandPriority s &&
  s.cc.c.ps.s.stack.isEmpty && decide (landUses g pl < landsAllowed R g pl) &&
  (findPlayableLand R g pl i).any (fun o => R.isLand o.p.name)

/-! ## 514.1 cleanup: discard down to maximum hand size (402.2) -/

/-- 701.9a: pl discards card i from their own hand to zone z (normally the graveyard; a new object, 400.7) -/
def disc1 (pl i : Nat) (z : Zone := .graveyard) : EffI := .first (fun o => o.p.id == i && isZ .hand pl o) z

/-- Destination for the ordinary discard move. Battlefield redirects use the entry
path in `discardMove`. Stack and outside-game redirects use the original destination. -/
def discZ (g : Game) (i : Nat) : Zone :=
  match ReplGame.replacedDiscard g i with
  | some (.move _ _ z _) => if z = .battlefield ∨ z = .stack ∨ z = .outside then .graveyard else z
  | _ => .graveyard

/-- the rows that applied to the discard write back (only when the card is in pl's hand: an event) -/
def discWb (g : Game) (pl i : Nat) : Game :=
  { g with ext := if g.objs.any (fun o => o.p.id == i && isZ .hand pl o)
      then (ReplGame.wbG (ReplGame.discardTrace g i) g).ext else g.ext }

theorem discZ_ok (g : Game) (i : Nat) : discZ g i ≠ .battlefield ∧ discZ g i ≠ .stack ∧ discZ g i ≠ .outside := by
  unfold discZ; split
  · split
    · exact ⟨by decide, by decide, by decide⟩
    · rename_i h; simp only [not_or] at h; exact h
  · exact ⟨by decide, by decide, by decide⟩

/-- Execute the resolved discard after committing its replacement trace. -/
def discardMove (g : Game) (pl id : Nat) : Game :=
  let before := discWb g pl id
  match ReplGame.replacedDiscard g id with
  | none => before
  | some (.move target .hand .battlefield mods) =>
    if target = id then
      match findHand before pl id with
      | some card => if canMoveCard .battlefield card then castFallbackEnter before card mods else before
      | none => before
    else before
  | _ => (disc1 pl id (discZ g id)).run before

theorem discardMove_cases (g : Game) (pl id : Nat) :
    discardMove g pl id = discWb g pl id ∨
    discardMove g pl id = (disc1 pl id (discZ g id)).run (discWb g pl id) ∨
    ∃ card ∈ g.objs, card.zone = .hand ∧ ∃ mods,
      discardMove g pl id = castFallbackEnter (discWb g pl id) card mods := by
  unfold discardMove
  dsimp only
  split
  · exact .inl rfl
  · split
    · split
      · rename_i card found
        split
        · have facts := List.find?_some found
          simp only [Bool.and_eq_true, beq_iff_eq] at facts
          exact .inr (.inr ⟨card, List.mem_of_find?_eq_some found, facts.1.2, _, rfl⟩)
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  · exact .inr (.inl rfl)

def discardWithReplacement (g : Game) (player id : Nat) : Game :=
  let after := recordDiscard g (discardMove g player id) player id
  let reveal := ReplGame.discardRevealDestination g id
    (ReplGame.replacedDiscard g id) (ReplGame.discardTrace g id)
  ReplGame.recordReplacedDiscardMadness g
    (ReplGame.revealDiscardResult g.evs.length id reveal after) id

theorem discardWithReplacement_objects (g : Game) (pl id : Nat) :
    (discardWithReplacement g pl id).objs = (discardMove g pl id).objs := by
  simp only [discardWithReplacement, ReplGame.recordReplacedDiscardMadness,
    ReplGame.revealDiscardResult, recordDiscard, recordDiscardAt]

theorem discardWithReplacement_fields (g : Game) (pl id : Nat) :
    (discardWithReplacement g pl id).outside = (discardMove g pl id).outside ∧
      (discardWithReplacement g pl id).ctleffs = (discardMove g pl id).ctleffs ∧
      (discardWithReplacement g pl id).fcast = (discardMove g pl id).fcast ∧
      ((discardWithReplacement g pl id).team, (discardWithReplacement g pl id).tshare,
        (discardWithReplacement g pl id).emp) =
        ((discardMove g pl id).team, (discardMove g pl id).tshare, (discardMove g pl id).emp) := by
  simp only [discardWithReplacement, ReplGame.recordReplacedDiscardMadness,
    ReplGame.revealDiscardResult, recordDiscard, recordDiscardAt, and_self]

/-- If the replacement removes the event, only its write-back is committed. -/
theorem discardWithReplacement_cancelled (g : Game) (pl id : Nat)
    (cancelled : ReplGame.replacedDiscard g id = none) :
    discardWithReplacement g pl id = discWb g pl id := by
  let updated := discWb g pl id
  have events : updated.evs = g.evs := rfl
  have receipt : recordDiscard g updated pl id = updated := by
    have missing : updated.evs[g.evs.length]? = none := by simp [events]
    unfold recordDiscard recordDiscardAt
    simp only [missing]
    cases updated
    simp
  have actual : discardMove g pl id = updated := by simp [discardMove, cancelled, updated]
  unfold discardWithReplacement
  rw [actual, receipt]
  simp only [cancelled, ReplGame.discardRevealDestination, ReplGame.revealDiscardResult_none]
  unfold ReplGame.recordReplacedDiscardMadness
  cases choice : ReplGame.discardMadness g id with
  | none => rfl
  | some selected =>
    obtain ⟨flag, cost⟩ := selected
    simp only [choice]
    split
    · simp [Mad.recordMadnessExileAt, events]; rfl
    · rfl

/-- A battlefield redirect uses the recorded entry modifications. Its
battlefield event creates neither a discard receipt nor a madness exile trigger. -/
theorem discardWithReplacement_battlefield (g : Game) (pl id : Nat) (card : GO)
    (mods : ReplOne.EntM) (chosen : ReplGame.replacedDiscard g id = some (.move id .hand .battlefield mods))
    (found : findHand (discWb g pl id) pl id = some card)
    (canEnter : canMoveCard .battlefield card = true) :
    discardWithReplacement g pl id = castFallbackEnter (discWb g pl id) card mods := by
  let moved := castFallbackEnter (discWb g pl id) card mods
  have hand : card.zone = .hand := by
    have test := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    exact test.1.2
  have events : moved.evs = g.evs ++ [.zone card.p.id g.fresh .hand .battlefield] := by
    obtain ⟨ext, e⟩ := ReplStack.fin_eq (discWb g pl id) mods (toBf (ReplStack.hookG (discWb g pl id) card.p.id mods) card)
    change (ReplStack.fin (discWb g pl id) mods (toBf (ReplStack.hookG (discWb g pl id) card.p.id mods) card)).evs = _
    rw [e]
    change g.evs ++ [.zone card.p.id g.fresh card.zone .battlefield] = _
    rw [hand]
  have receipt : recordDiscard g moved pl id = moved := by
    unfold recordDiscard recordDiscardAt
    simp only [events, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, ite_self]
    rw [← events]
  have actual : discardMove g pl id = moved := by
    simp only [discardMove, chosen, if_pos rfl, found, canEnter, ite_true, moved]
  unfold discardWithReplacement
  rw [actual, receipt]
  simp only [chosen, ReplGame.discardRevealDestination, publicZ, Bool.not_true, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ite_false, ReplGame.revealDiscardResult_none]
  unfold ReplGame.recordReplacedDiscardMadness
  cases choice : ReplGame.discardMadness g id with
  | none => rfl
  | some selected =>
    obtain ⟨flag, cost⟩ := selected
    simp only [choice]
    split
    · simp [Mad.recordMadnessExileAt, events]; rw [← events]
    · rfl

/-- 514.1: pl discards the chosen cards, one by one, only while over the maximum
(choices past the maximum, or not in pl's hand, are ignored); each discard through the game's rows -/
def discardTo (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : Game :=
  ids.foldl (fun g i => if overMax R g pl then discardWithReplacement g pl i else g) g

/-- 514.1 then 514.2: the discard; once the hand is down to the maximum, damage is removed and
"until end of turn" effects end (cleanupG). While still over the maximum, nothing else happens. -/
def discG (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : Game :=
  let g1 := discardTo R pl ids g
  if overMax R g1 pl then g1 else cleanupG g1

/-- 514.1 / 805.4: each teammate discards only from their own hand.
Damage and expiring effects are cleaned up only when every hand is within its limit. -/
def discardTeam (R : Rules) (ids : List Nat) (seats : List Nat) (g : Game) : Game :=
  seats.foldl (fun state pl => discardTo R pl ids state) g

/-- The Boolean reports whether a shared discard is incomplete. -/
def discTeamG (R : Rules) (ap : Nat) (ids : List Nat) (g : Game) : Game × Bool :=
  if teamTurns g then
    let g1 := discardTeam R ids (drawStepSeats ap g) g
    if turnOverMax R g1 ap then (g1, true) else (cleanupG g1, false)
  else (discG R ap ids g, false)

theorem discTeamG_preserves (R : Rules) (ap : Nat) (ids : List Nat) (g : Game) (P : Game → Prop)
    (h : P g) (discard : ∀ state pl, P state → P (discardTo R pl ids state))
    (clean : ∀ state, P state → P (cleanupG state)) :
    P (discTeamG R ap ids g).1 := by
  unfold discTeamG
  split
  · dsimp only
    have folded : ∀ seats state, P state → P (discardTeam R ids seats state) := by
      intro seats state hp
      induction seats generalizing state with
      | nil => exact hp
      | cons pl more ih => exact ih _ (discard _ pl hp)
    have hd := folded (drawStepSeats ap g) g h
    split
    · exact hd
    · exact clean _ hd
  · unfold discG
    dsimp only
    split
    · exact discard _ ap h
    · exact clean _ (discard _ ap h)

/-- 514.1: cleanup waits for every player taking this turn to meet their hand limit. -/
def holdC (R : Rules) (s : FC) : Bool := s.pos.step == .cleanup && turnOverMax R s.cc.c.ps.s.g s.pos.active

/-- Queue discard triggers from each cleanup batch. An incomplete batch
retains the waits until discarding is complete. -/
def cleanupMadnessWaits (R : Rules) (before : Game) (cc : CC) : CC :=
  let state := cc.c.ps.s
  let events := (state.g.evs.drop before.evs.length).filter fun event => match event with
    | .zone _ _ .hand _ => true
    | .ext tag _ => tag == madnessExiledEventTag
    | _ => false
  let waits := (trigNew R.abil R.tmore R.tonce before state.g events).filter (fun w => state.wif w.ab state.g)
  { cc with c := { cc.c with ps := { cc.c.ps with s := { state with pend := state.pend ++ waits } } } }

theorem cleanupMadnessWaits_ok (R : Rules) (before : Game) (cc : CC) (h : Inv cc.c) :
    Inv (cleanupMadnessWaits R before cc).c := by
  refine ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, ?_⟩, h.2.2⟩
  intro w hw
  rcases List.mem_append.mp hw with old | fresh
  · exact h.2.1.2.2 w old
  · exact collect_not_spell _ _ _ _ w (trigNew_sub _ _ _ _ _ _ w (List.mem_filter.mp fresh).1)

/-- 514.1 + 514.3a: after the required discards, check for SBAs and triggers.
If discarding is incomplete, stay in cleanup without offering priority. -/
def discStep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) : FIn → FC
  | .discard ids =>
    let ap := s.pos.active
    let cleanup := discTeamG R ap ids s.cc.c.ps.s.g
    let cc1 := cleanupMadnessWaits R s.cc.c.ps.s.g { s.cc with c := setGame cleanup.1 s.cc.c }
    if cleanup.2 || overMax R cleanup.1 ap then
      { s with cc := prune { cc1 with c := { cc1.c with ps := { cc1.c.ps with stepDone := true } } } }
    else
      let cc2 := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X cc1
      let quiet := cc2.c.ps.s.stack.isEmpty
      { s with cc := { cc2 with c := { cc2.c with ps := { cc2.c.ps with stepDone := quiet, passes := 0 } } }, again := !quiet }
  | _ => s

def DQ (s : WG) : Prop := Valid12 s.g ∧ WinOK s ∧ TokensOnBf s.g ∧ Valid₆ s

theorem firstTo_cases (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) r, firstTo q z f l = some r →
    ∀ x ∈ r.1, x ∈ l ∨ (x.zone = z ∧ ∃ o ∈ l, q o = true ∧ x.token = o.token)
  | [], _, h => by simp [firstTo] at h
  | o :: os, r, h => by
    intro x hx
    unfold firstTo at h
    split at h
    · rename_i hq
      cases h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr ⟨rfl, o, List.mem_cons_self .., hq, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hx)
    · cases hd : firstTo q z f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl (List.mem_cons_self ..)
        · rcases firstTo_cases q z f os r' hd x hx with h1 | ⟨h1, o', ho', h2, h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨h1, o', List.mem_cons_of_mem _ ho', h2, h3⟩

theorem moveHeld_ok (pl i : Nat) (origin z : Zone)
    (sourceZone : origin ≠ .battlefield ∧ origin ≠ .phased) (hz : z ≠ .battlefield ∧ z ≠ .stack ∧ z ≠ .outside) (s : WG) (h : DQ s) :
    DQ { s with g := (EffI.first (fun o => o.p.id == i && isZ origin pl o) z).run s.g } := by
  have hz' : ¬ (z = .stack ∨ z = .outside) := by rintro (e | e); exact hz.2.1 e; exact hz.2.2 e
  have hb : (z == Zone.battlefield) = false := by simp [hz.1]
  have he : ∀ g0 g : Game, entZ z g0 g = g := fun g0 g => by unfold entZ; rw [if_neg (fun e => hz.1 e.1)]
  have t2 := effOf_T2 (fun _ => .first (fun o => o.p.id == i && isZ origin pl o) z) (0, 0) s ⟨h.1, h.2.1⟩
  refine ⟨t2.1, t2.2, ?_, ?_⟩
  · intro x hx ht
    simp only [EffI.run, if_neg hz', moveFirst, he] at hx
    split at hx
    · exact h.2.2.1 x hx ht
    · rename_i r hr
      rcases firstTo_cases _ _ _ _ r hr x hx with h1 | ⟨_, o, ho, hq, htk⟩
      · exact h.2.2.1 x h1 ht
      · simp only [nbfx, nbf, hb, Bool.false_and, Bool.not_false, Bool.true_and] at hq
        simp only [Bool.and_eq_true, isZ, beq_iff_eq] at hq
        rcases sourceZone with ⟨noField, noPhased⟩
        rcases h.2.2.1 o ho (htk ▸ ht) with field | phased
        · exact (noField (hq.2.2.2.1.symm.trans field)).elim
        · exact (noPhased (hq.2.2.2.1.symm.trans phased)).elim
  · intro x hx hzs
    simp only [EffI.run, if_neg hz', moveFirst, he] at hx
    split at hx
    · exact h.2.2.2 x hx hzs
    · rename_i r hr
      rcases firstTo_cases _ _ _ _ r hr x hx with h1 | ⟨h1, _⟩
      · exact h.2.2.2 x h1 hzs
      · rw [h1] at hzs; exact absurd hzs hz.2.1

theorem disc1_ok (pl i : Nat) (z : Zone) (hz : z ≠ .battlefield ∧ z ≠ .stack ∧ z ≠ .outside)
    (s : WG) (h : DQ s) : DQ { s with g := (disc1 pl i z).run s.g } :=
  moveHeld_ok pl i .hand z (by decide) hz s h

theorem discardWithReplacement_ok (player id : Nat) (s : WG) (h : DQ s) :
    DQ { s with g := discardWithReplacement s.g player id } := by
  let before := discWb s.g player id
  have ready : DQ { s with g := before } := h
  have done : DQ { s with g := discardMove s.g player id } := by
    rcases discardMove_cases s.g player id with same | moved | ⟨card, present, hand, mods, entered⟩
    · rwa [same]
    · rw [moved]; exact disc1_ok player id _ (discZ_ok s.g id) _ ready
    · rw [entered]
      exact castFallbackEnter_inv { s with g := before } card mods (by simp [hand]) present
        ready.1 ready.2.1 ready.2.2.1 ready.2.2.2
  unfold discardWithReplacement ReplGame.recordReplacedDiscardMadness recordDiscard recordDiscardAt
  exact ⟨done.1, done.2.1, done.2.2.1, done.2.2.2⟩

theorem discardTo_ok (R : Rules) (pl : Nat) : ∀ (ids : List Nat) (s : WG), DQ s → DQ { s with g := discardTo R pl ids s.g }
  | [], _, h => h
  | i :: is, s, h => by
    unfold discardTo; simp only [List.foldl_cons]
    have h1 : DQ { s with g := if overMax R s.g pl then discardWithReplacement s.g pl i else s.g } := by
      split
      · exact discardWithReplacement_ok pl i s h
      · exact h
    exact discardTo_ok R pl is _ h1

theorem discG_ok (R : Rules) (pl : Nat) (ids : List Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (discG R pl ids c.ps.s.g) c) ∧ Valid₆ (setGame (discG R pl ids c.ps.s.g) c).ps.s := by
  have d := discardTo_ok R pl ids c.ps.s ⟨h.1, h.2.1, h.2.2, h6⟩
  have i1 : Inv (setGame (discardTo R pl ids c.ps.s.g) c) := ⟨d.1, d.2.1, d.2.2.1⟩
  unfold discG; dsimp only; split
  · exact ⟨i1, d.2.2.2⟩
  · exact ⟨editG_inv _ cleanup_pure _ i1, editG_v6 _ cleanup_pure (setGame (discardTo R pl ids c.ps.s.g) c) d.2.2.2⟩

theorem discardTeam_ok (R : Rules) (ids : List Nat) :
    ∀ (seats : List Nat) (s : WG), DQ s → DQ { s with g := discardTeam R ids seats s.g }
  | [], _, h => h
  | pl :: rest, s, h => discardTeam_ok R ids rest _ (discardTo_ok R pl ids s h)

theorem discTeamG_ok (R : Rules) (ap : Nat) (ids : List Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (discTeamG R ap ids c.ps.s.g).1 c) ∧ Valid₆ (setGame (discTeamG R ap ids c.ps.s.g).1 c).ps.s := by
  unfold discTeamG
  split
  · dsimp only
    let d := discardTeam R ids (drawStepSeats ap c.ps.s.g) c.ps.s.g
    have hd := discardTeam_ok R ids (drawStepSeats ap c.ps.s.g) c.ps.s ⟨h.1, h.2.1, h.2.2, h6⟩
    have hi : Inv (setGame d c) := ⟨hd.1, hd.2.1, hd.2.2.1⟩
    split
    · exact ⟨hi, hd.2.2.2⟩
    · exact ⟨editG_inv _ cleanup_pure _ hi, editG_v6 _ cleanup_pure (setGame d c) hd.2.2.2⟩
  · exact discG_ok R ap ids c h h6

theorem landC_ok (R : Rules) (c : CS) (pl i : Nat) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (landC R c pl i) ∧ Valid₆ (landC R c pl i).ps.s := by
  unfold landC; split
  · exact ⟨h, h6⟩
  · rename_i o ho
    obtain ⟨hmem, origin⟩ := findPlayableLand_loc R c.ps.s.g pl i o ho
    have nonpermanent : o.zone ≠ .battlefield ∧ o.zone ≠ .phased := by
      rcases origin with hand | graveyard | exile <;> simp [*]
    have hz : o.zone ≠ .stack := by
      rcases origin with hand | graveyard | exile <;> simp [*]
    split
    · split
      · rename_i hd
        have hz : landDest c.ps.s.g o.p.id o.zone ≠ .battlefield ∧ landDest c.ps.s.g o.p.id o.zone ≠ .stack ∧ landDest c.ps.s.g o.p.id o.zone ≠ .outside := by
          refine ⟨hd, ?_, ?_⟩ <;> (unfold landDest; split <;> (try split) <;> simp_all)
        have d := moveHeld_ok (holderOf o) o.p.id o.zone _ nonpermanent hz c.ps.s ⟨h.1, h.2.1, h.2.2, h6⟩
        have i1 : Inv (setGame ((EffI.first (fun x => x.p.id == o.p.id && isZ o.zone (holderOf o) x) (landDest c.ps.s.g o.p.id o.zone)).run c.ps.s.g) c) := ⟨d.1, d.2.1, d.2.2.1⟩
        exact ⟨setGame_inv { (EffI.first (fun x => x.p.id == o.p.id && isZ o.zone (holderOf o) x) (landDest c.ps.s.g o.p.id o.zone)).run c.ps.s.g with tlands := c.ps.s.g.tlands + 1, landSeats := pl :: c.ps.s.g.landSeats } (setGame ((EffI.first (fun x => x.p.id == o.p.id && isZ o.zone (holderOf o) x) (landDest c.ps.s.g o.p.id o.zone)).run c.ps.s.g) c) i1 rfl rfl rfl, d.2.2.2⟩
      · let source := landEntryObject pl o
        let hooked := ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)
        have idWord : source.p.id = o.p.id := landEntryObject_id pl o
        have fresh : Valid12 (toBf hooked source) := by
          simp only [Valid12, Valid₁, Valid₂, toBf, idWord, hooked, ReplStack.hookG]
          refine freshMove c.ps.s.g.objs c.ps.s.g.fresh o.p.id _ ?_ h.1.1 h.1.2
          simp only [entCopy_id, entO_id, SB.Perm.reborn]
          rfl
        have hI : Inv ({ c with ps := { c.ps with s := { c.ps.s with g := toBf hooked source }, passes := 0 } } : CS) :=
          ⟨fresh, ⟨toBf_valid4 { c.ps.s with g := hooked } source o hz hmem idWord.symm h.1.2 h.2.1.1,
            toBf_valid5 _ _ h.2.1.2.1, h.2.1.2.2⟩, toBf_tokens _ _ h.2.2⟩
        have hV := toBf_v6 { c.ps.s with g := (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) } (landEntryObject pl o) h6
        -- R92: the land-play counter (Game.tlands) is bookkeeping on top of the move
        have hI' := setGame_inv { toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o) with tlands := c.ps.s.g.tlands + 1, landSeats := pl :: c.ps.s.g.landSeats, ext := landExt c.ps.s.g (landMods c.ps.s.g o.p.id o.zone) (toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o)) } _ hI rfl rfl rfl
        have hV' := v6_of_back { c.ps.s with g := toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o) }
          { c.ps.s with g := { toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o) with tlands := c.ps.s.g.tlands + 1, landSeats := pl :: c.ps.s.g.landSeats, ext := landExt c.ps.s.g (landMods c.ps.s.g o.p.id o.zone) (toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o)) } }
          (keeps_of_map _ _ rfl) (fun x hx _ => hx) hV
        exact ⟨hI', hV'⟩
    · exact ⟨h, h6⟩

theorem discStep_ok (R ctr cpy dest tgt legal X) (s : FC) (i : FIn)
    (h : Inv s.cc.c ∧ Valid₆ s.cc.c.ps.s ∧ CombatOK s.cc) :
    Inv (discStep R ctr cpy dest tgt legal X s i).cc.c ∧ Valid₆ (discStep R ctr cpy dest tgt legal X s i).cc.c.ps.s ∧
      CombatOK (discStep R ctr cpy dest tgt legal X s i).cc := by
  unfold discStep; split
  · rename_i ids
    have d := discTeamG_ok R s.pos.active ids s.cc.c h.1 h.2.1
    let cc1 := { s.cc with c := setGame (discTeamG R s.pos.active ids s.cc.c.ps.s.g).1 s.cc.c }
    have waits := cleanupMadnessWaits_ok R s.cc.c.ps.s.g cc1 d.1
    dsimp only
    split
    · exact ⟨waits, d.2, prune_ok _⟩
    · have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
        (cleanupMadnessWaits R s.cc.c.ps.s.g cc1) waits d.2
      exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
  · exact h

theorem discStep_prio (R ctr cpy dest tgt legal X) (s : FC) (i : FIn) (h : PrioOK R.table.n s.cc.c) :
    PrioOK R.table.n (discStep R ctr cpy dest tgt legal X s i).cc.c := by
  unfold discStep; split
  · rename_i ids
    dsimp only
    split
    · exact h
    · have hp := cmove_prio R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
        (cleanupMadnessWaits R s.cc.c.ps.s.g
          { s.cc with c := setGame (discTeamG R s.pos.active ids s.cc.c.ps.s.g).1 s.cc.c }) h
      exact ⟨hp.1, hp.2.1, R.table.hn⟩
  · exact h

/-- 500.4: when a step or phase ends, unused mana empties from every pool -/
def emptyPools (ps : List Mana) : List Mana := ps.map (fun _ => {})

/-- 702.189a (R43, GAPS 338 (2)): the red each seat keeps when a step ends; only while combat goes on
(a combat step other than end of combat ends), capped by the red still in the pool -/
def keepK (inC : Bool) (c : CS) : Nat → Nat := fun q => if inC then min (c.fireK q) (c.pools.getD q {}).r else 0

/-- 500.4 + 702.189a: step-end emptying sparing the kept red -/
def emptyPoolsK (k : Nat → Nat) (ps : List Mana) : List Mana := ps.mapIdx (fun q _ => ({ r := k q } : Mana))

theorem emptyPoolsK_default (ps : List Mana) : emptyPoolsK (fun _ => 0) ps = emptyPools ps := by
  apply List.ext_getElem <;> simp [emptyPoolsK, emptyPools]

theorem emptyPoolsK_length (k) (ps : List Mana) : (emptyPoolsK k ps).length = ps.length := by simp [emptyPoolsK]

/-- the step that ends is a combat step before end of combat -/
def inCombatS (st : Step) : Bool := st = .beginCombat || st = .attackers || st = .blockers || st = .damage

/-- 104.3a: player pl concedes: they lose the game (it takes effect at once, 104.3a; the
usual leave-the-game handling of 800.4a follows like any loss) -/
def concedeG (g : Game) (pl : Nat) : Game :=
  { g with pls := g.pls.mapIdx (fun k p => if k = pl then { p with lost := true } else p),
           evs := g.evs ++ (if (g.pls[pl]?.map (·.lost)).getD true then [] else [.lost pl]) }   -- R27 (GAPS 318): 104.3a/603.10f the loss is an event

/-- Restore front-face printed values while preserving counters and attachment state. -/
def frontValues (o : GO) (p : SB.Perm) : SB.Perm :=
  { nrmP o p with
    loyalty := p.loyalty
    defense := p.defense
    attachOK := p.attachOK
    worldTs := p.worldTs }

/-- 712.12a: a face-down double-faced card reveals its front face. A copy
effect can still determine the visible characteristics. -/
def revealUp (g : Game) (o : GO) : GO :=
  let front :=
    if o.lay == Lay.tdfc || o.lay == Lay.mdfc then
      match o.cvo with
      | none => { o with p := frontValues o o.p }
      | some copied => { o with cvo := some (frontValues o copied) }
    else o
  { front with p := { front.p with ts := g.fresh } }

theorem revealUp_kept (g : Game) : Kept (revealUp g) := by
  intro o
  unfold revealUp
  dsimp only
  split
  · split
    · unfold frontValues nrmP
      split <;> simp [wear]
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 613.7f: the permanent turned face up takes the next timestamp. -/
def stampG (g : Game) (i : Nat) : List GO :=
  g.objs.map (fun o => if o.p.id == i then revealUp g o else o)

theorem stampG_idz (g : Game) (i : Nat) :
    (stampG g i).map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [stampG, List.map_map]
  apply List.map_congr_left
  intro o _
  simp only [Function.comp]
  split
  · exact Prod.ext (revealUp_kept g o).1 (revealUp_kept g o).2.1
  · rfl

theorem stampG_zt (g : Game) (i : Nat) : (stampG g i).map zt = g.objs.map zt := by
  simp only [stampG, List.map_map]
  apply List.map_congr_left
  intro o _
  simp only [Function.comp]
  split
  · exact Prod.ext (revealUp_kept g o).2.1 (revealUp_kept g o).2.2.1
  · rfl

def turnUpXTag : Nat := 127

/-- 702.37f and 702.168e: the value an ability of this permanent reads,
keyed by the identity that took the special action. -/
def turnUpX (g : Game) (i : Nat) : Nat :=
  ((g.ext turnUpXTag).find? (fun row => row.head? == some (i : Int))).map
    (fun row => (row.getD 1 0).toNat) |>.getD 0

def attachedFaceComponent (g : Game) (permanent component : Nat) : Bool :=
  g.objs.any (fun o => o.p.id == component && o.partOf == some permanent)

def withoutFaceDownGroup (g : Game) (permanent : Nat) : List (Nat × (Int × Int) × Nat) :=
  g.down.filter (fun row => row.1 != permanent && !attachedFaceComponent g permanent row.1)

def instantOrSorceryComponent (g : Game) (permanent : Nat) : Bool :=
  g.objs.any (fun o => o.partOf == some permanent && (o.nrm.getD o.p).nonperm)

/-- 708.8: turn a permanent face up in place, using the front face of a
double-faced card and giving the permanent a new timestamp. -/
def upG (g : Game) (i : Nat) (choice : Option Nat := none) : Game :=
  StickerClock.renew
    { g with down := withoutFaceDownGroup g i, tback := g.tback.filter (·.1 != i),
             objs := stampG g i, fresh := g.fresh + 1,
             ext := fun tag => if tag = turnUpXTag then
               match choice with
               | some x => [(i : Int), (x : Int)] ::
                   (g.ext tag).filter (fun row => row.head? != some (i : Int))
               | none => g.ext tag
               else g.ext tag } i

theorem upG_fresh_le (g : Game) (i : Nat) (choice : Option Nat := none) :
    g.fresh + 1 ≤ (upG g i choice).fresh := by
  simp [upG, StickerClock.renew]

theorem turnUpX_chosen (g : Game) (i x : Nat) : turnUpX (upG g i (some x)) i = x := by
  simp [turnUpX, upG, StickerClock.renew, turnUpXTag, StickerTrace.tag]

/-- 116.2b/702.37e (R21): pl may turn i face up now: i is a face-down permanent on the battlefield
that pl controls, and its own turn-face-up procedure is available and paid (Rules.mayUp) -/
def upOK (R : Rules) (g : Game) (pl i : Nat) : Bool :=
  g.down.any (·.1 == i) && g.objs.any (fun o => o.p.id == i && onBf o && o.p.ctrl == pl) && R.mayUp g i &&
    !(g.objs.any fun o => o.p.id == i && onBf o && o.p.nonperm) && !instantOrSorceryComponent g i   -- W2 (701.40g, 701.58g): a face-down permanent represented by an instant or sorcery card is revealed and stays face down

/-- 702.37e/702.168d (R23, GAPS 315c): paying the turn-face-up cost from pl's pool (601.2h-style, 116.2b) -/
def upPay (R : Rules) (c : CS) (pl i : Nat) : Option Mana := CR.Gm.payS c pl (R.upCost c.ps.s.g i)   -- 107.4h (R27, GAPS 314): {S} needs snow mana

/-- the pool after the turn-face-up cost is paid (unchanged when it can't be: the caller checks upPay) -/
def upPaid (R : Rules) (c : CS) (pl i : Nat) : CS :=
  { c with pools := c.pools.set pl ((upPay R c pl i).getD (c.pools.getD pl {})) }


/-- Apply the ordinary replacement pipeline to the counter placed as
a permanent turns face up through its megamorph procedure. -/
def megamorphCounter (g : Game) (i : Nat) : Game :=
  let event := ReplOne.REv.prim i (.plus i 1)
  let ready := ReplGame.wbG (ReplGame.traceG g event) g
  match ReplGame.replG g event with
  | some (.prim src (.plus target amount)) => prim src ready (.plus target amount)
  | _ => ready

theorem megamorphCounter_result (g : Game) (i n : Nat)
    (replacement : ReplGame.replG g (.prim i (.plus i 1)) = some (.prim i (.plus i n))) :
    megamorphCounter g i =
      prim i (ReplGame.wbG (ReplGame.traceG g (.prim i (.plus i 1))) g) (.plus i n) := by
  simp [megamorphCounter, replacement]

def faceUpEventTag : Nat := 154

/-- The permanent keeps its identity and emits a face-up event, which
is distinct from entering the battlefield. -/
def faceUpEvent (source : Nat) : Event :=
  .ext faceUpEventTag [Int.ofNat source]

def turnedFaceUpOnSelf : GPat
  | source, .ext tag [id] => tag == faceUpEventTag && id == (source.p.id : Int)
  | _, _ => false

@[simp] theorem turnedFaceUpOnSelf_event (source : GO) (id : Nat) :
    turnedFaceUpOnSelf source (faceUpEvent id) = ((id : Int) == (source.p.id : Int)) := by
  simp [turnedFaceUpOnSelf, faceUpEvent]

def turnUpLogged (g : Game) (i : Nat) (choice : Option Nat := none) : Game :=
  { upG g i choice with evs := g.evs ++ [faceUpEvent i] }

def upBoard (R : Rules) (g : Game) (i : Nat) : Game :=
  let faceUp := turnUpLogged g i (R.upChoice g i)
  let result := if R.upMega g i then megamorphCounter faceUp i else faceUp
  { faceUp with objs := result.objs, fresh := result.fresh, evs := result.evs, ext := result.ext }

/-- Collect triggers for the completed turn and any counter placement
before checking state-based actions. -/
def upReady (R : Rules) (cc : CC) (player i : Nat) : CC :=
  let before := cc.c.ps.s.g
  let ready := { cc with c := setGame (upBoard R before i) (upPaid R cc.c player i) }
  trigC R.abil R.tmore R.tonce before ready

theorem megamorphCounter_shape (g : Game) (i : Nat) :
    (megamorphCounter g i).objs.map (fun o => (o.p.id, o.zone)) =
      g.objs.map (fun o => (o.p.id, o.zone)) ∧
    g.fresh ≤ (megamorphCounter g i).fresh ∧
    (megamorphCounter g i).objs.map zt = g.objs.map zt := by
  unfold megamorphCounter
  dsimp only
  split
  · rename_i src target amount _
    have written := ReplGame.wbG_book (ReplGame.traceG g (.prim i (.plus i 1))) g
    have kept := prim_keeps_ids src (ReplGame.wbG (ReplGame.traceG g (.prim i (.plus i 1))) g) (.plus target amount)
    exact ⟨kept.1.trans (congrArg _ written.1), Nat.le_trans written.2.1 kept.2,
      (prim_zt _ _ _).trans (congrArg _ written.1)⟩
  · have written := ReplGame.wbG_book (ReplGame.traceG g (.prim i (.plus i 1))) g
    exact ⟨congrArg _ written.1, written.2.1, congrArg _ written.1⟩

theorem upBoard_shape (R : Rules) (g : Game) (i : Nat) :
    (upBoard R g i).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    g.fresh ≤ (upBoard R g i).fresh ∧ (upBoard R g i).objs.map zt = g.objs.map zt := by
  unfold upBoard
  dsimp only
  have clock := Nat.le_trans (Nat.le_succ g.fresh) (upG_fresh_le g i (R.upChoice g i))
  split
  · have h := megamorphCounter_shape (turnUpLogged g i (R.upChoice g i)) i
    exact ⟨h.1.trans (stampG_idz g i), Nat.le_trans clock h.2.1, h.2.2.trans (stampG_zt g i)⟩
  · exact ⟨stampG_idz g i, clock, stampG_zt g i⟩

/-! ## 116.2 special actions exiling a hand card (R31, GAPS 340 (4)): 702.170a/b plot, 702.143a/b foretell -/

def saOrigin (g : Game) (id : Nat) : Zone :=
  ((objById g id).map (·.zone)).getD .hand

/-- The card moved by this special action. The stack has its own mover. -/
def saQ (id : Nat) (origin : Zone := .hand) : GO → Bool :=
  fun o => o.zone != .stack && (o.zone == origin && o.p.id == id && !o.token)

/-- A plot permission may give the card's plot ability another zone.
Other exiling special actions continue to find their source in hand. -/
def plotAccessible (R : Rules) (g : Game) (player index : Nat) (card : GO) : Bool :=
  card.owner == player && !card.token && !card.emblem &&
    ([.library, .battlefield, .graveyard, .exile, .command] : List Zone).contains card.zone &&
    R.exSAk card.p.name index == 1 && R.plotElsewhere g player card

def saFind (R : Rules) (g : Game) (pl i k : Nat) : Option (GO × (Cost × Cost × Bool)) := do
  let source ← (findHand g pl i).orElse (fun _ => (objById g i).filter (plotAccessible R g pl k))
  let costs ← (R.exSA source.p.name)[k]?
  some (source, costs)

/-- R9 (item C, 614.6): where the card the exile-from-hand special action moves goes after the one step (exile
unless a row sends it elsewhere; the battlefield, the stack or outside the game are not applied, OWN CALL) -/
def saDest (g : Game) (i : Nat) : Zone :=
  match ReplGame.moveDest g i (saOrigin g i) .exile with
  | some z => if z = .battlefield ∨ z = .stack ∨ z = .outside then .exile else z
  | none => .exile

theorem saDest_ok (g : Game) (i : Nat) : saDest g i ≠ .battlefield ∧ saDest g i ≠ .stack ∧ saDest g i ≠ .outside := by
  unfold saDest; split
  · split <;> simp_all
  · simp

/-- 702.170a/702.143a: the card is exiled (a new object, 400.7, zone event) and its owner gets the
lasting permission on the new object: castable for the given cost on a later turn (702.170d,
702.143a), at sorcery timing for plot -/
def saG (g : Game) (i owner : Nat) (a : Cost × Cost × Bool) : Game :=
  { moveFirst (saQ i (saOrigin g i)) (saDest g i) g with
    lcast := (owner, g.fresh, a.2.1) :: (moveFirst (saQ i (saOrigin g i)) (saDest g i) g).lcast,
    lcastT := (g.fresh, g.cleanups, true, a.2.2) :: (moveFirst (saQ i (saOrigin g i)) (saDest g i) g).lcastT }

/-- the pool after the special action's cost is paid (the caller checks it can be) -/
def saPaid (c : CS) (pl : Nat) (k : Cost) : CS :=
  { c with pools := c.pools.set pl ((payS c pl k).getD (c.pools.getD pl {})) }

theorem saG_back (g : Game) (i owner : Nat) (a : Cost × Cost × Bool) :
    ∀ o ∈ (saG g i owner a).objs, o ∈ g.objs ∨ o.zone = saDest g i := by
  intro o ho
  have ho' : o ∈ (moveFirst (saQ i (saOrigin g i)) (saDest g i) g).objs := ho
  unfold moveFirst at ho'; split at ho'
  · exact .inl ho'
  · rename_i r hr; exact firstTo_mem _ _ _ _ r hr o ho'

theorem saC_ok (c : CS) (i owner : Nat) (a : Cost × Cost × Bool) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (saG c.ps.s.g i owner a) c) ∧ Valid₆ (setGame (saG c.ps.s.g i owner a) c).ps.s := by
  have hb := saG_back c.ps.s.g i owner a
  have hk : Keeps c.ps.s.g (saG c.ps.s.g i owner a) :=
    keeps_first (fun o => o.zone == saOrigin c.ps.s.g i && o.p.id == i && !o.token) (saDest c.ps.s.g i) c.ps.s.g
  have hback : Keeps (saG c.ps.s.g i owner a) c.ps.s.g := by
    intro o ho hz
    rcases hb o ho with ho | ho
    · exact ⟨o, ho, rfl, hz⟩
    · rw [ho] at hz; have := saDest_ok c.ps.s.g i; simp_all
  refine ⟨⟨moveFirst_valid _ _ _ h.1, ⟨?_, ?_, h.2.1.2.2⟩, ?_⟩, v6_of_back c.ps.s _ hback (fun x hx _ => hx) h6⟩
  · intro x hx hs
    obtain ⟨o, ho, hid, hz⟩ := h.2.1.1 x hx hs
    obtain ⟨o', ho', hid', hz'⟩ := hk o ho hz
    exact ⟨o', ho', hid'.trans hid, hz'⟩
  · intro o ho
    rcases hb o ho with ho | ho
    · exact h.2.1.2.1 o ho
    · constructor
      · intro e; rw [ho] at e; have := saDest_ok c.ps.s.g i; simp_all
      · intro e; rw [ho] at e; have := saDest_ok c.ps.s.g i; simp_all
  · intro o ho htk
    have ho' : o ∈ (moveFirst (saQ i (saOrigin c.ps.s.g i)) (saDest c.ps.s.g i) c.ps.s.g).objs := ho
    unfold moveFirst at ho'; split at ho'
    · exact h.2.2 o ho' htk
    · rename_i r hr
      rcases CR.GameValidAll.firstTo_tok _ _ _ _ r hr o ho' with h1 | ⟨x, hx, hq, htk'⟩
      · exact h.2.2 o h1 htk
      · have notToken : x.token = false := by
          simp [saQ] at hq
          exact hq.2.2
        exact Bool.noConfusion (notToken.symm.trans (htk' ▸ htk))
/-- 115.6: modes may provide a target range. Modes without a minimum
keep the exact target count from their existing card data. -/
def targetCountOK (R : Rules) (name mode count : Nat) : Bool :=
  match R.minTg name mode with
  | none => count == R.ntg name mode
  | some lower => decide (lower ≤ count ∧ count ≤ R.ntg name mode)

theorem targetCountOK_interval (R : Rules) (name mode count lower : Nat)
    (h : R.minTg name mode = some lower) :
    targetCountOK R name mode count = true ↔ lower ≤ count ∧ count ≤ R.ntg name mode := by
  simp [targetCountOK, h]

/-- 601.2b/c/f: the announced choices are legal: an existing mode, X only if the cost has {X}, the
number of targets the mode needs, every target legal now, none twice within one "target" (115.3) -/
def choiceOK (R : Rules) (g : Game) (legal : Game → Tgt → Bool) (src nm md x : Nat) (tg : List Tgt) : Bool :=
  !R.isLand nm &&   -- 305.9 (R20): a land card is never cast as a spell
    decide (md < R.modes nm) && (R.xs nm != 0 || x == 0) && targetCountOK R nm md tg.length && tg.all (legalG legal g src) &&
    !tg.contains (.obj g.fresh) &&   -- 115.5 (R18): the spell (it will be object g.fresh on the stack) is no target of itself
    tgroupsOK (R.tinst nm md) tg     -- 115.3 (R19): no duplicate within one instance of "target"


/-- A mode allowing zero targets can be announced with an empty list
when its non-target cast choices are valid. -/
theorem choiceOK_zero_targets (R : Rules) (g : Game) (legal : Game → Tgt → Bool) (source name mode x : Nat)
    (hland : R.isLand name = false) (hmode : mode < R.modes name)
    (hx : R.xs name ≠ 0 ∨ x = 0) (hzero : R.minTg name mode = some 0) :
    choiceOK R g legal source name mode x [] = true := by
  simp [choiceOK, targetCountOK, hland, hmode, hx, hzero]
  generalize R.tinst name mode = groups
  induction groups with
  | nil => rfl
  | cons _ more ih => simpa [tgroupsOK] using ih

/-- 708.2a/708.4 (R31, GAPS 315): a face-down spell has no name and no text: one mode, no {X}, no
targets, not a land card; its announcement is checked against these characteristics, not the
printed card's -/
def fdR (R : Rules) : Rules :=
  { R with modes := fun _ => 1, ntg := fun _ _ => 0, minTg := fun _ _ => none, xs := fun _ => 0, tinst := fun _ _ => [], isLand := fun _ => false }

/-- the card data the castC announcement check reads: the face-down view when cast face down -/
def chR (R : Rules) (fd : Bool) : Rules := if fd then fdR R else R

theorem chR_up (R : Rules) : chR R false = R := rfl

/-! ## item 0 (12-09): every generic special action (Rules.sa, SAct) keeps the loop invariants, once for all -/

theorem sact_idz (a : SAct) (pl : Nat) (g : Game) :
    (a.run pl g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [SAct.run, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (a.hh pl g o).1, (a.hh pl g o).2.1]

theorem sact_zt (a : SAct) (pl : Nat) (g : Game) : (a.run pl g).objs.map zt = g.objs.map zt := by
  simp only [SAct.run, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, zt, (a.hh pl g o).2.1, (a.hh pl g o).2.2.1]

theorem sactC_ok (a : SAct) (pl : Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (a.run pl c.ps.s.g) c) ∧ Valid₆ (setGame (a.run pl c.ps.s.g) c).ps.s :=
  ⟨setGame_inv_of_fresh_le _ c h (sact_idz a pl _) (Nat.le_add_right _ _) (sact_zt a pl _),
   v6_of_back c.ps.s _ (keeps_of_map _ _ (sact_idz a pl _).symm) (fun x hx _ => hx) h6⟩
/-- A special action can pay life only if the chosen amount is
available and the cost event is permitted. -/
def specialLifePaymentAllowed (g : Game) (player amount : Nat) : Bool :=
  amount == 0 || (decide ((amount : Int) ≤ lifeV g player) &&
    !ReplGame.costProhibited g (.prim player (.life player (-(amount : Int)))))

@[simp] theorem specialLifePaymentAllowed_zero (g : Game) (player : Nat) :
    specialLifePaymentAllowed g player 0 = true := rfl

/-- A special action may require mana and life before its effect runs. -/
def specialActionReady (action : SAct) (pos : TurnPos) (c : CS) (player : Nat) : Bool :=
  seatAllowed c.ps.s.g c.ps.holder player && action.ok pos c.ps.s.g player &&
    (!action.se || c.ps.s.stack.isEmpty) &&
    specialLifePaymentAllowed c.ps.s.g player (action.lifeFee pos c.ps.s.g player) &&
    (action.fee pos c.ps.s.g player).all (fun fee => (payS c player fee).isSome)

def specialActionPaid (action : SAct) (pos : TurnPos) (c : CS) (player : Nat) : CS :=
  let paid := (action.fee pos c.ps.s.g player).bind fun fee =>
    (payS c player fee).map fun pool => (c.pools.set player pool, snowAfter c player fee.snowS)
  let result := paid.getD (c.pools, c.snow)
  { c with pools := result.1, snow := result.2 }

@[simp] theorem specialActionPaid_ps (action : SAct) (pos : TurnPos) (c : CS) (player : Nat) :
    (specialActionPaid action pos c player).ps = c.ps := rfl

def specialActionAt (action : SAct) (pos : TurnPos) : SAct :=
  { action with ev := fun player g =>
      match action.turnEvent pos player with
      | none => action.ev player g
      | some event => action.ev player g ++ [event] }

def specialActionPayLife (player amount : Nat) (c : CS) : CS :=
  let g := c.ps.s.g
  let after := if amount = 0 then g else
    let d := -(amount : Int)
    let event := ReplOne.REv.prim player (.life player d)
    let written := ReplGame.wbG (ReplGame.traceG g event) g
    let loss := match ReplGame.replG g event with
      | none => 0
      | some (.prim _ (.life affected delta)) =>
          if affected = player ∧ delta ≤ 0 then delta else d
      | some _ => d
    prim player written (.life player loss)
  setGame after c

@[simp] theorem specialActionPayLife_zero (player : Nat) (c : CS) :
    specialActionPayLife player 0 c = c := rfl

theorem specialActionPayLife_objs (player amount : Nat) (c : CS) :
    (specialActionPayLife player amount c).ps.s.g.objs = c.ps.s.g.objs := by
  unfold specialActionPayLife
  dsimp only
  split
  · rfl
  · dsimp only [setGame]
    let event := ReplOne.REv.prim player (.life player (-(amount : Int)))
    let trace := ReplGame.traceG c.ps.s.g event
    let after := ReplGame.wbG trace c.ps.s.g
    have step (loss : Int) : (prim player after (.life player loss)).objs = after.objs := by
      simp only [prim]
      split <;> rfl
    exact (step _).trans (ReplGame.wbG_book trace c.ps.s.g).1

theorem specialActionPayLife_dkeeps (player amount : Nat) (c : CS) :
    DKeeps c.ps.s.g (specialActionPayLife player amount c).ps.s.g := by
  unfold specialActionPayLife
  dsimp only [setGame]
  split
  · exact DKeeps.refl _
  · let event := ReplOne.REv.prim player (.life player (-(amount : Int)))
    let trace := ReplGame.traceG c.ps.s.g event
    have store : DKeeps c.ps.s.g (ReplGame.wbG trace c.ps.s.g) := by
      unfold ReplGame.wbG
      split <;> exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    exact store.trans (prim_dkeeps player _ _)

theorem specialActionPayLife_ok (player amount : Nat) (c : CS)
    (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (specialActionPayLife player amount c) ∧
      Valid₆ (specialActionPayLife player amount c).ps.s := by
  have keeps := specialActionPayLife_dkeeps player amount c
  exact ⟨setGame_inv_of_fresh_le _ c h keeps.ids keeps.fresh keeps.zt,
    v6_of_back c.ps.s _ (keeps_of_map _ _ keeps.ids.symm) (fun x hx _ => hx) h6⟩

def specialActionBase (action : SAct) (pos : TurnPos) (c : CS) (player : Nat) : CS :=
  let paid := specialActionPaid action pos c player
  let paid := specialActionPayLife player (action.lifeFee pos c.ps.s.g player) paid
  setGame ((specialActionAt action pos).run player paid.ps.s.g) paid

def specialDiscardG (g : Game) (player id : Nat) : Game :=
  discardWithReplacement g player id

def specialActionMove (action : SAct) (pos : TurnPos) (c : CS) (player : Nat) : CS :=
  let edited := specialActionBase action pos c player
  let game := match action.takeOutside player c.ps.s.g with
    | some id => bringOut edited.ps.s.g player (fun card => card.p.id == id) .hand
    | none => match action.discardCard player c.ps.s.g with
      | none => edited.ps.s.g
      | some id => specialDiscardG edited.ps.s.g player id
  setGame game edited

def addSpecialActionDelays (c : CS) (delays : List DT) : CS :=
  let g := c.ps.s.g
  setGame { g with dnew := match delays with
    | [] => g.dnew
    | d :: ds => g.dnew ++ d :: ds } c

def specialActionApply (action : SAct) (pos : TurnPos) (c : CS) (player : Nat) : CS :=
  let moved := specialActionMove action pos c player
  addSpecialActionDelays moved (action.delayed player c.ps.s.g moved.ps.s.g)

theorem bringOutHand_ok (c : CS) (player id : Nat) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    let after := setGame (bringOut c.ps.s.g player (fun card => card.p.id == id) .hand) c
    Inv after ∧ Valid₆ after.ps.s := by
  let e := EffI.fromOut player (fun card => card.p.id == id) .hand
  have hv := effOf_T2 (fun _ => e) (0, 0) c.ps.s ⟨h.1, h.2.1⟩
  have ht : TokensOnBf (e.run c.ps.s.g) := by
    show TokensOnBf (bringOut c.ps.s.g player (fun card => card.p.id == id) .hand)
    rcases bringOut_cases c.ps.s.g player (fun card => card.p.id == id) .hand with he | ⟨card, rest, _, _, _, _, he⟩
    · rw [he]; exact h.2.2
    · rw [he]
      intro o ho token
      rcases List.mem_append.mp ho with before | fresh
      · exact h.2.2 o before token
      · have eq := List.mem_singleton.mp fresh
        subst o
        cases token
  exact ⟨⟨hv.1, hv.2, ht⟩, v6_of_back c.ps.s _ (EffI.back e c.ps.s.g) (fun x hx _ => hx) h6⟩

private theorem specialActionMove_ok (action : SAct) (pos : TurnPos) (c : CS) (player : Nat)
    (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (specialActionMove action pos c player) ∧ Valid₆ (specialActionMove action pos c player).ps.s := by
  have paid := specialActionPayLife_ok player (action.lifeFee pos c.ps.s.g player)
    (specialActionPaid action pos c player) h h6
  have base : Inv (specialActionBase action pos c player) ∧ Valid₆ (specialActionBase action pos c player).ps.s :=
    sactC_ok (specialActionAt action pos) player _ paid.1 paid.2
  unfold specialActionMove
  dsimp only
  split
  · exact bringOutHand_ok _ _ _ base.1 base.2
  · split
    · exact base
    · rename_i id hdiscard
      have d := discardWithReplacement_ok player id (specialActionBase action pos c player).ps.s
        ⟨base.1.1, base.1.2.1, base.1.2.2, base.2⟩
      exact ⟨⟨d.1, d.2.1, d.2.2.1⟩, d.2.2.2⟩

private theorem addSpecialActionDelays_ok (c : CS) (delays : List DT)
    (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (addSpecialActionDelays c delays) ∧ Valid₆ (addSpecialActionDelays c delays).ps.s :=
  ⟨h, h6⟩

theorem specialActionApply_ok (action : SAct) (pos : TurnPos) (c : CS) (player : Nat)
    (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (specialActionApply action pos c player) ∧ Valid₆ (specialActionApply action pos c player).ps.s := by
  obtain ⟨hm, hm6⟩ := specialActionMove_ok action pos c player h h6
  exact addSpecialActionDelays_ok _ _ hm hm6

end CR.GameValidAll

import CR.Discover
/-!
# 608.2g: casting a spell while another spell or ability resolves (GAPS 128, discover/cascade/free casts)

One general mechanism, used by every "you may cast it (without paying its mana cost)" effect:
* the resolving effect records a permission `(player, object, fallback zone)` in Game.fcast
  (discover: `Discover.grantFree`, fallback = hand, 701.57a);
* a resolving copy instruction creates its copy in the original card's zone and gives that
  identity its own permission. Pending copies survive the state check between casting inputs;
* core casting (Gm.cast) finds a card in the hand OR an object a permission names (`findCast`,
  any zone but the stack and the battlefield); for a permitted object priority (117.1a) and
  timing (307.1) are ignored (608.2g), everything else of 601.2 is the same: the castC input's
  choiceOK (modes, X, number of targets, every target legal by `legalG`), costChoiceOK,
  divChoiceOK, payment, the move to the stack as a new object (400.7) with its zone event, the
  choices recorded for resolution, 115.10 target events;
* the cost is the alternative cost "nothing" plus the chosen additional costs (118.9, 118.9d,
  `costFree`); a free cast may not pick another alternative cost (118.9a) and X is 0 (107.3b);
* the loop (lstep) holds a free-cast window while permissions wait: only castC inputs naming a
  permitted object are taken; any other input closes it: unused permissions end and their
  fallbacks apply (`dropFC`: discover's card goes to the hand), then SBAs and triggers.
Every whole-game theorem (lrun_all, lrun_seats, lrun_targets_ok, ...) covers it.
-/
namespace CR.FreeCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

abbrev castableCardCopy := GameValid.castableCardCopy

/-- 112.2a: ownership of the offered copy follows the player who
creates it and receives the permission. -/
theorem castableCardCopy_owner (g : Game) (player : Nat) (source : GO) :
    (castableCardCopy g player source).owner = player := rfl

abbrev offerFreeCardCopy := GameValid.offerFreeCardCopy

theorem offered_copy_preserves_profiles (g offered : Game) (player source : Nat)
    (original : GO) (found : objById g source = some original)
    (copied : offerFreeCardCopy g player source = some offered) :
    let copy := castableCardCopy g player original
    copy ∈ offered.objs ∧ original ∈ offered.objs ∧
      copy.nrm = original.nrm ∧ copy.alt = original.alt ∧ copy.lay = original.lay ∧
      copy.zone = original.zone ∧ freeFor offered player g.fresh = true := by
  have originalMem := List.mem_of_find?_eq_some found
  simp [GameValid.offerFreeCardCopy, found] at copied
  rcases copied with ⟨_, rfl⟩
  simp [GameValid.castableCardCopy, originalMem, freeFor, List.any_append]

theorem offer_card_copy_valid (g offered : Game) (player source : Nat)
    (valid : Valid12 g) (copied : offerFreeCardCopy g player source = some offered) : Valid12 offered := by
  cases found : objById g source with
  | none => simp [GameValid.offerFreeCardCopy, found] at copied
  | some original =>
    simp [GameValid.offerFreeCardCopy, found] at copied
    rcases copied with ⟨_, rfl⟩
    have untouched : g.objs.filter (fun o => o.p.id != g.fresh) = g.objs := by
      apply List.filter_eq_self.mpr
      intro o member
      have issued := valid.1 o member
      simp
      omega
    have completed := freshMove g.objs g.fresh g.fresh (castableCardCopy g player original)
      rfl valid.1 valid.2
    rwa [untouched] at completed

/-- 707.12a: every source yields a separate casting permission and copy.
A source that cannot be copied skips only that offer. -/
def offerFreeCardCopies (g : Game) (player : Nat) (sources : List Nat) : Game :=
  sources.foldl (fun state source => offerFreeCopyRun state player source) g

theorem offer_card_copies_valid (player : Nat) (sources : List Nat) (g : Game)
    (valid : Valid12 g) : Valid12 (offerFreeCardCopies g player sources) := by
  induction sources generalizing g with
  | nil => exact valid
  | cons source rest next =>
    unfold offerFreeCardCopies
    rw [List.foldl_cons]
    cases created : offerFreeCardCopy g player source with
    | none => simpa [offerFreeCardCopies, offerFreeCopyRun, created] using next g valid
    | some offered =>
      simpa [offerFreeCardCopies, offerFreeCopyRun, created] using
        next offered (offer_card_copy_valid g offered player source valid created)

/-- A resolving instruction can offer each requested card copy. -/
def offerFreeCardCopiesEffect (player : Nat) : List Nat → EffI
  | [] => .prims 0 []
  | source :: rest => .seq (.offerCopy player source) (offerFreeCardCopiesEffect player rest)

theorem offerFreeCardCopiesEffect_run (player : Nat) (sources : List Nat) (g : Game) :
    (offerFreeCardCopiesEffect player sources).run g = offerFreeCardCopies g player sources := by
  induction sources generalizing g with
  | nil => rfl
  | cons source rest next =>
    exact next (offerFreeCopyRun g player source)

private def payOfferedCost (g : Game) (player card : Nat) : Game :=
  if freeFor g player card then
    { g with ext := fun tag => if tag = normalResolutionCostTag then
        [(player : Int), (card : Int)] :: g.ext tag else g.ext tag }
  else g

/-- 707.12: offer a same-zone copy for an immediate cast that pays its
chosen profile's normal costs. -/
def offerPaidCardCopy (player source : Nat) : EffI :=
  .bind (.offerCopy player source) fun card =>
    .book (fun g => payOfferedCost g player card) (fun g => by
      dsimp only
      unfold payOfferedCost
      split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem paid_copy_price (g : Game) (player source : Nat) (copy : Game)
    (offered : offerFreeCardCopy g player source = some copy)
    (permission : freeFor copy player g.fresh = true) :
    let after := (offerPaidCardCopy player source).run g
    freeFor after player g.fresh = true ∧ freePriceFor after player g.fresh = false := by
  have result : offerFreeCopyRun g player source = copy := by
    simp only [offerFreeCopyRun,
      show GameValid.offerFreeCardCopy g player source = some copy from offered, Option.getD_some]
  simp only [offerPaidCardCopy, EffI.run, result, payOfferedCost, permission, ite_true]
  refine ⟨permission, ?_⟩
  simp [freePriceFor, normalResolutionCost, normalResolutionCostTag]

private def splitCopyExample : Game :=
  let left : SB.Perm :=
    { id := 0, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 11 }
  let normal := { left with name := 10 }
  let split : GO :=
    { zone := .exile, token := false, copy := false, owner := 0,
      lay := Lay.split, p := normal, nrm := some normal,
      alt := [left, { left with name := 12 }] }
  { objs := [split], pls := [{ life := 20, poison := 0, drewEmpty := false, lost := false }], fresh := 1 }

example :
    (offerFreeCardCopy splitCopyExample 0 0).bind (fun g =>
      (findCast g 0 1).map (fun copy =>
        ((copy.showAlt 1).p.name, (copy.showAlt 2).p.name, copy.zone, copy.copy))) =
      some (11, 12, .exile, true) := by
  rfl

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let instruction : SB.Perm :=
    { id := 1, name := 20, ctrl := 0, tough := 0, damage := 0, dt := false,
      legend := false, ctype := 2 ^ SB.CT.sorcery }
  let board := { splitCopyExample with
    objs := splitCopyExample.objs ++ [{ zone := .stack, p := instruction }],
    pls := [player, player], fresh := 2 }
  let ps : PS := { s := { g := board, stack := [(1, 0)] },
                   active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{}, {}] } } }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => []
      eff := fun entry => if entry == (1, 0) then offerFreeCardCopiesEffect 0 [0, 0] else .prims 0 []
      cost := fun _ => { colored := {}, generic := 5 }, sorc := fun _ => true
      ab := fun _ => [], mab := fun _ => [], main := true }
  let step := lstep rules (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false
  let offered := step (step start (.m .pass)) (.m .pass)
  match offered.cc.c.ps.s.g.fcast with
  | [(0, left, none), (0, right, none)] =>
    let ready := { offered with cc.c.ps.s.g.faceCh := fun id => if id == left then 1 else 2 }
    let firstSpell := ready.cc.c.ps.s.g.fresh
    let first := step ready (.castC left 0 0 [])
    let secondSpell := first.cc.c.ps.s.g.fresh
    let second := step first (.castC right 0 0 [])
    let close := step first (.m .pass)
    let onlyRight := step ready (.castC right 0 0 [])
    let closeRight := step onlyRight (.m .pass)
    let firstGame := first.cc.c.ps.s.g
    let secondGame := second.cc.c.ps.s.g
    let closedGame := close.cc.c.ps.s.g
    first.cc.c.ps.s.stack == [(firstSpell, 0)] &&
      (objById firstGame firstSpell).any (fun o => o.zone == .stack && o.p.name == 11 && o.copy) &&
      freeFor firstGame 0 right &&
      (objById firstGame right).any (fun o => o.zone == .exile && o.copy) &&
      second.cc.c.ps.s.stack == [(secondSpell, 0), (firstSpell, 0)] &&
      (objById secondGame secondSpell).any (fun o => o.zone == .stack && o.p.name == 12 && o.copy) &&
      closedGame.fcast.isEmpty && (objById closedGame right).isNone &&
      (objById closedGame 0).any (fun o => o.zone == .exile && !o.copy) &&
      close.cc.c.ps.s.stack == [(firstSpell, 0)] &&
      freeFor onlyRight.cc.c.ps.s.g 0 left &&
      (objById closeRight.cc.c.ps.s.g left).isNone &&
      (objById closeRight.cc.c.ps.s.g firstSpell).any
        (fun o => o.zone == .stack && o.p.name == 12 && o.copy)
  | _ => false

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let board := { splitCopyExample with pls := [player, player] }
  let offered := (EffI.seq (offerPaidCardCopy 0 0) (offerPaidCardCopy 0 0)).run board
  let ps : PS := {
    s := { g := { offered with faceCh := fun id => if id == 1 then 1 else 2 } }
    active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{ c := 3 }, {}] } } }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun name => { colored := {}, generic := if name == 11 then 2 else 4 }
      xs := fun name => if name == 11 then 1 else 0
      sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true }
  let step := lstep rules (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false
  let refused := step start (.castC 2 0 0 [])
  let cast := step start (.castC 1 0 1 [])
  let after := cast.cc.c.ps.s.g
  refused.cc.c.ps.s.stack.isEmpty &&
    (refused.cc.c.pools.head?).any (·.c == 3) &&
    cast.cc.c.ps.s.stack == [(3, 0)] &&
    (cast.cc.c.pools.head?).any (·.c == 0) &&
    (objById after 3).any (fun o => o.zone == .stack && o.p.name == 11 && o.copy) &&
    freeFor after 0 2 && !freePriceFor after 0 2

/-! ## core casting -/

/-- THEOREM (608.2g, 601.2a): with a permission, an object is cast whoever holds priority and
whatever the timing: it goes onto the stack on top as a new object, the zone event names the
zone it came from (exile for discover/cascade), the permission is used up, and exactly the
cost is paid -/
theorem cast_free (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) (o : GO) (p' : Mana)
    (hfr : freeFor c.ps.s.g pl i = true) (hf : findCast c.ps.s.g pl i = some o)
    (hp : spellPay c pl i o (cost o.p.name) = some p') :
    let c' := Gm.cast cost sorc m c pl i
    c'.ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack ∧
    c'.ps.s.g.fcast = c.ps.s.g.fcast.filter (fun f => f.2.1 != o.p.id) ∧
    p'.total + (cost o.p.name).allMana.colored.total + ((cost o.p.name).allMana.generic + (cost o.p.name).allMana.snowS) = (c.pools.getD pl {}).total ∧
    Event.zone o.p.id c.ps.s.g.fresh o.zone .stack ∈ c'.ps.s.g.evs := by
  simp only
  unfold Gm.cast; rw [if_neg (by simp [hfr]), hf]; simp only
  rw [if_neg (by simp [hfr]), hp]; simp only
  exact ⟨trivial, rfl, spellPay_conserves _ _ _ _ _ _ hp, by simp [toStack]⟩

/-- 112.1b: a successfully cast offered card copy is a spell on the
stack and retains its copy status under the casting player’s control. -/
theorem cast_offered_copy_is_spell (cost : Nat → Cost) (sorc : Nat → Bool) (main : Bool)
    (c : CS) (player card : Nat) (o : GO) (pool : Mana)
    (free : freeFor c.ps.s.g player card = true) (found : findCast c.ps.s.g player card = some o)
    (copy : o.copy = true) (owner : o.owner = player)
    (paid : spellPay c player card o (cost o.p.name) = some pool) :
    let after := Gm.cast cost sorc main c player card
    after.ps.s.stack.head? = some (c.ps.s.g.fresh, 0) ∧
      ∃ spell ∈ after.ps.s.g.objs, spell.p.id = c.ps.s.g.fresh ∧
        spell.zone = .stack ∧ spell.copy = true ∧ spell.owner = player ∧ spell.p.ctrl = player := by
  dsimp only
  unfold Gm.cast
  rw [if_neg (by simp [free]), found]
  simp only [free, Bool.true_eq_false, false_and, ite_false, paid]
  exact ⟨rfl, stackCard c.ps.s.g o (some player), by simp [toStack], rfl, rfl, copy, owner, rfl⟩

/-- THEOREM (601.3): without any permission waiting, casting is exactly casting from the hand -/
theorem cast_no_free (c : CS) (pl i : Nat) (h : c.ps.s.g.fcast = []) (hl : c.ps.s.g.lcast = []) (he : c.ps.s.g.ext 10 = []) (ha : adventureFor c.ps.s.g pl i = false)
    (hp : preparedFor c.ps.s.g pl i = false) :
    findCast c.ps.s.g pl i = findHand c.ps.s.g pl i := findCast_hand _ _ _ h hl he ha hp

/-- a permitted object is never on the stack or the battlefield -/
theorem free_zone (g : Game) (pl i : Nat) (o : GO) (h : findCast g pl i = some o) :
    o.zone ≠ .stack ∧ o.zone ≠ .battlefield := ⟨(findCast_spec _ _ _ _ h).2.2.1, (findCast_spec _ _ _ _ h).2.2.2⟩

/-- Add the any-type spending clause to a permission for this player and
card. The spending clause is read only when casting with that permission. -/
def markAnyTypeCast (player card : Nat) (lasting : Bool) : EffI :=
  .book (fun g =>
    let row := anyTypeCastRow g player card lasting
    { g with ext := fun tag => if tag = anyTypeCastTag then g.ext tag ++ row.toList else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-! ## the cost (118.9) -/

/-- THEOREM (118.9, 118.9d): the free cast's total cost is the alternative cost "nothing" plus
exactly the chosen additional costs -/
theorem free_cost (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) :
    costCast R true nm alt adds nm = adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) zeroCost := by
  simp [costCast, costFree]

/-- with X = 0 (107.3b) the X rule adds nothing to it -/
theorem free_cost_x (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) :
    costX { R with cost := costCast R true nm alt adds } nm 0 nm =
      adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) zeroCost := by
  simp [costX, costCast, costFree]

/-- THEOREM (118.9): with no additional costs a free cast costs nothing (the mana cost is not paid) -/
theorem free_cost_nothing (R : Rules) (nm : Nat) (alt : Option Nat) :
    costCast R true nm alt [] nm = zeroCost := by simp [costCast, costFree]

/-- a normal cast keeps the 601.2f total cost -/
theorem normal_cost (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) :
    costCast R false nm alt adds = costA R nm alt adds := rfl

/-! ## the castC input: same legality checks -/

/-- THEOREM (601.2b-d, 608.2g): a castC input that changes anything passed every check of a
normal cast (choiceOK: modes, X, number of targets, every target legal by legalG; costChoiceOK;
divChoiceOK). An immediate-cast permission prevents another alternative cost and requires X = 0
when the offered cost has no X symbols. The object lookup accounts for graveyard permission rows. -/
theorem castC_checks (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv
    (hd : s.cc.c.ps.stepDone = false)
    (hne : fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) ≠ s) :
    ∃ o, findCast (gyP R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o ∧
      choiceOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg = true ∧
      costChoiceOK (ckR R o) o.p.name alt adds = true ∧ divChoiceOK R o.p.name md tg dv = true ∧
      (freePriceFor s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = true →
        alt = none ∧ (resolutionCastVariableSymbols s.cc.c.ps.s.g
          (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = 0 → x = 0)) := by
  revert hne
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]
  split
  · intro h; exact absurd rfl h
  · rename_i o hf
    split
    · rename_i hc
      intro _
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
      refine ⟨o, hf, h1, h2, h3.1, fun hfr => ?_⟩
      simp only [resolutionCastChoiceOK, freeChoiceOK, frL, hfr, Bool.true_or, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h4
      exact ⟨h4.1, fun noSymbols => by simpa [noSymbols] using h4.2⟩
    · intro h; exact absurd rfl h

/-- the caster of a permitted object is the permission's player (not the priority holder) -/
theorem castPl_free (g : Game) (h i : Nat) (f : Nat × Nat × Option Zone) (hf : g.fcast.find? (fun f => f.2.1 == i) = some f) :
    castPl g h i = f.1 := by simp [castPl, hf]

theorem castPl_none (g : Game) (h i : Nat) (hn : g.fcast = []) (hs : teamTurns g = false) : castPl g h i = h := by simp [castPl, hn, hs]

/-! ## the window -/

/-- THEOREM (608.2g): while permissions wait, an input that does not use one is no normal input:
the window closes (permissions end, fallbacks apply) and nothing else happens -/
theorem lstep_decline (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hn : (needProt s && !i.isProt) = false)
    (hw : waitF s = true) (hi : i.freeIn s.cc.c.ps.s.g = false) :
    lstep R ctr cpy dest tgt legal X a s i =
      annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X (dropFC R ctr cpy dest tgt legal X s))) := by
  simp [lstep, hg, hn, hw, hi]

/-- THEOREM (608.2g): closing the window leaves no permission -/
theorem window_closed (c : CS) : (dropC c).ps.s.g.fcast = [] := dropC_fcast c

/-- THEOREM (608.2g): with no permission waiting the window gate is shut: the loop is unchanged -/
theorem lstep_no_window (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hn : (needProt s && !i.isProt) = false) (h0 : s.cc.c.ps.s.g.fcast = []) :
    lstep R ctr cpy dest tgt legal X a s i =
      annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))) := by
  simp [lstep, hg, hn, waitF, h0]

/-- THEOREM (701.57a): a discovered card granted for a free cast and not cast goes into its
owner's hand when the window closes (if it is still where it was) -/
theorem discover_fallback_hand (g : Game) (pl h : Nat) (o : GO)
    (ho : g.objs.find? (fun o => o.p.id == h && o.zone != .stack && (o.zone != .battlefield && o.zone != .phased)) = some o)
    (free : paidResolutionFallback g pl o.p.id = false) :
    dropOne g (pl, h, some .hand) = moveTo g o .hand := by
  simp [dropOne, ho, castFallback, free]

/-- discover's permission carries the hand fallback (701.57a) -/
theorem discover_grant (pl h : Nat) (g : Game) :
    ((Discover.grantFree pl h).run g).fcast = g.fcast ++ [(pl, h, some .hand)] := rfl

/-- a permission with no fallback leaves the object where it is (608.2g: it stays, e.g. in exile) -/
theorem stays (g : Game) (pl h : Nat) : dropOne g (pl, h, none) = g := rfl

end CR.FreeCast

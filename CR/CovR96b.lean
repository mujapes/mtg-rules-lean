import CR.CovR96a
import CR.CovW1_K11
import CR.CovW0_K25
set_option linter.deprecated false
/-!
# R96 (bundle B1, card faces) part 2: adventurer (716), omen (721), prototype (719), preparation (723) cards

The layout-specific behaviour of the loop's cast (`FaceStep.fcstepF`, run by gstep / lstep): which
choices of a set of characteristics each layout allows (`faceOK`), what the loop then evaluates,
what is on the stack, what the spell becomes when it leaves the stack, what a copy is.
General forms are in CR/CovR96a; here each is tied to the layout whose rule states it.
Quantified over every rules record, state and input; no card names.

The Adventure and Omen resolution destinations are implemented in GameValidStackP4.
This file also supplies the profile readers used by effects that inspect an inset.
-/
namespace CR.CovR96b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CovR96a

/-- Read the printed inset for a face-up object independently of the
profile selected for casting or currently used on the stack. -/
private def insetProfile (layout : Nat) (g : Game) (o : GO) : Option SB.Perm :=
  let (actual, profile) := CR.CovW1_K11.insetNow g o
  if actual == layout then profile else none

private theorem insetProfile_showAlt (layout : Nat) (g : Game) (o : GO) (face : Nat) :
    insetProfile layout g (o.showAlt face) = insetProfile layout g o := by
  unfold insetProfile
  rw [CR.CovW1_K11.insetNow_congr g _ _ (showAlt_kept face o).1 (GO.showAlt_insetValues face o)]

/-- 716.2a: the reader for effects that refer to an object that has an
Adventure. The card and its Adventure spell both expose the inset. -/
def adventureProfile (g : Game) (o : GO) : Option SB.Perm :=
  insetProfile Lay.adventure g o

theorem adventureProfile_faceUp (g : Game) (o : GO) (layout : (CR.CovW1_K11.insetNow g o).1 = Lay.adventure) :
    adventureProfile g o = (CR.CovW1_K11.insetNow g o).2 := by
  simp [adventureProfile, insetProfile, layout]

theorem adventureProfile_showAlt (g : Game) (o : GO) (face : Nat) :
    adventureProfile g (o.showAlt face) = adventureProfile g o :=
  insetProfile_showAlt Lay.adventure g o face

/-- 721.2a: the reader for effects that refer to an object that has an Omen. -/
def omenProfile (g : Game) (o : GO) : Option SB.Perm :=
  insetProfile Lay.omen g o

theorem omenProfile_faceUp (g : Game) (o : GO) (layout : (CR.CovW1_K11.insetNow g o).1 = Lay.omen) :
    omenProfile g o = (CR.CovW1_K11.insetNow g o).2 := by
  simp [omenProfile, insetProfile, layout]

theorem omenProfile_showAlt (g : Game) (o : GO) (face : Nat) :
    omenProfile g (o.showAlt face) = omenProfile g o :=
  insetProfile_showAlt Lay.omen g o face

/-- THEOREM (709.2 / 716.2c / 721.2c / 723.2c, one statement for every layout): a card printed with
several sets of characteristics is ONE card. Choosing a set makes no second object anywhere: the
game has as many objects, and every player as many cards in hand, as before the choice. -/
theorem one_card (s : FC) (j k pl : Nat) :
    (faceIn s j k).cc.c.ps.s.g.objs.length = s.cc.c.ps.s.g.objs.length ∧
    handSize (faceIn s j k).cc.c.ps.s.g pl = handSize s.cc.c.ps.s.g pl :=
  split_one_card s j k pl

/-- a cast that does not go through leaves no trace of the choice: the game is exactly as before
(the chosen set never stays in use on a card in a hand, graveyard, library or exile) -/
theorem failed_cast_no_trace (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hfr : (fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd)).cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) = s := by
  simp only [fcstepF, hd, Bool.false_eq_true, ite_false, faceStep, ho, hn, Option.isNone_some] at hfr ⊢
  have restored (attempt : FC)
      (fresh : (faceBack s attempt).cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh) :
      faceBack s attempt = s := by
    by_cases same : attempt.cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh
    · simp [faceBack, same]
    · simp [faceBack, same] at fresh
  split
  · rename_i allowed
    rw [if_pos allowed] at hfr
    exact restored _ hfr
  · rfl

/-- the two choices of a card whose inset frame (or other face) may be cast: both are accepted -/
theorem two_choices (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n f : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.adventure ∨ o.lay = Lay.omen ∨ o.lay = Lay.prototype) (hb : o.alt = [f])
    (hk : s.cc.c.ps.s.g.faceCh j = k) (h1 : k ≤ 1) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j k) (.castC j md x tg alt adds dv fd)) := by
  have ordinary : (forceTransformed false s o || disturbTransformed R s alt o) = false := by
    rcases hl with layout | layout | layout <;>
      simp [forceTransformed, disturbTransformed, transformCastCard, layout, Lay.adventure, Lay.omen, Lay.prototype, Lay.tdfc]
  have choice : announcedFace s j o fd = k := by
    rcases hl with layout | layout | layout <;>
      simp [announcedFace, layout, hk, Lay.adventure, Lay.omen, Lay.prototype, Lay.tdfc, Lay.mdfc]
  rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn ordinary, choice]
  have : faceOK false o k = true := by
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hl with hl | hl | hl <;> rcases hk' with rfl | rfl <;>
      simp [faceOK, hl, hb, Lay.mdfc, Lay.split, Lay.fuse, Lay.adventure, Lay.omen, Lay.prototype]
  simp [this]

/-! ## 716 adventurer cards -/

/-- THEOREM (716.3): as a player casts an adventurer card they choose whether they cast it normally
or as an Adventure: the loop accepts either choice and runs its cast with the card's normal set
(choice 0) or the Adventure's set (choice 1) in use. -/
theorem adventure_choice (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n f : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.adventure) (hb : o.alt = [f]) (hk : s.cc.c.ps.s.g.faceCh j = k) (h1 : k ≤ 1) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j k) (.castC j md x tg alt adds dv fd)) ∧
    (o.showAlt 0).p = wear n o.p ∧ (o.showAlt 1).p = wear f o.p :=
  ⟨two_choices R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n f k hd ho hn (Or.inl hl) hb hk h1,
   showAlt_zero o n hn (by simp [hl, Lay.adventure, Lay.fuse]), showAlt_alt_fields o 0 f (by simp [hb]) (by simp [hl, Lay.adventure, Lay.prototype])⟩

/-- THEOREM (716.3a): casting an adventurer card as an Adventure, only the alternative
characteristics are evaluated to see if it can be cast: the announcement check failing for the
Adventure's set refuses the cast, whatever the creature (normal) set would allow. -/
theorem adventure_only_alt_evaluated (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) (o : GO) (n f : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hh : findHand s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder j) j = some o)
    (_hl : o.lay = Lay.adventure) (hb : o.alt = [f]) (hk : s.cc.c.ps.s.g.faceCh j = 1)
    (hc : let prepared := faceIn s j 1
      let g := prepared.cc.c.ps.s.g
      let player := castPl g prepared.cc.c.ps.holder j
      choiceOK (resolutionCastRules (ckR R (o.showAlt 1)) g player j f.name)
        g legal j f.name md x tg = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg) = s :=
  chosen_evaluated R ctr cpy dest tgt legal X a s j md x tg o n f 0 hd ho hn hh hk (by simp [hb]) hc

/-- THEOREM (716.3b): while on the stack as an Adventure, the spell has only its alternative
characteristics: the object the loop's cast puts on the stack carries the Adventure's set (its name
is the Adventure's, not the card's). -/
theorem adventure_spell_alt_only (g : Game) (o : GO) (f : SB.Perm) (hb : o.alt = [f]) (hl : o.lay = Lay.adventure) :
    (((({ o.showAlt 1 with zone := Zone.stack, p := ({ (wear f o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt 1) }).reborn } : GO)) ∈ (toStack g (o.showAlt 1)).objs)) ∧
    (({ (wear f o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt 1) }).reborn).name = f.name :=
  ⟨by simpa [GO.castAlternate, hl, Lay.adventure, Lay.prototype] using spell_has_chosen g o 0 f (by simp [hb]), by simp [wear]⟩

/-- THEOREM (716.3c + 716.2b): if an Adventure spell is copied, the copy is also an Adventure: the
loop's copy has the alternative characteristics in use (the same name as the spell, not the card's
normal name), and the alternative set itself is among the values copied. -/
theorem adventure_copy (s : WG) (c : Option Nat) (o : GO) (hl : o.lay = Lay.adventure) (hu : o.altUp = true)
    (faceUp : downNow s.g o.p.id = false) :
    (CR.CopySpellLoop.copyObj s c o).lay = Lay.adventure ∧ (CR.CopySpellLoop.copyObj s c o).altUp = true ∧
    (CR.CopySpellLoop.copyObj s c o).p.name = o.p.name ∧ (CR.CopySpellLoop.copyObj s c o).alt = o.alt :=
  have values := copy_keeps_sets s c o faceUp
  ⟨values.2.2.1.trans hl, values.2.2.2.2.trans hu, values.2.2.2.1, values.2.1⟩

/-- ("has an Adventure", a definition of the phrase: not counted) an object "has an Adventure" whether or not it currently uses it: the printed
alternative set stays on the object through the choice, the cast and the move off the stack. -/
theorem has_adventure_always (g : Game) (o : GO) (k : Nat) (hl : o.lay = Lay.adventure) :
    (o.showAlt k).lay = Lay.adventure ∧ (o.showAlt k).alt = o.alt ∧
    (∃ x ∈ (toStack g o).objs, x.p.id = g.fresh ∧ x.lay = Lay.adventure ∧ x.alt = o.alt) :=
  ⟨(showAlt_data o k).2.2.1.trans hl, (showAlt_data o k).2.1,
   by obtain ⟨x, hx, hi, _, ha, hy⟩ := toStack_keeps_data g o; exact ⟨x, hx, hi, hy.trans hl, ha⟩⟩

/-! ## 721 omen cards -/

/-- THEOREM (721.3): as a player casts an omen card they choose whether they cast it normally or as
an Omen: either choice is accepted by the loop. -/
theorem omen_choice (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n f : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.omen) (hb : o.alt = [f]) (hk : s.cc.c.ps.s.g.faceCh j = k) (h1 : k ≤ 1) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j k) (.castC j md x tg alt adds dv fd)) ∧
    (o.showAlt 0).p = wear n o.p ∧ (o.showAlt 1).p = wear f o.p :=
  ⟨two_choices R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n f k hd ho hn (Or.inr (Or.inl hl)) hb hk h1,
   showAlt_zero o n hn (by simp [hl, Lay.omen, Lay.fuse]), showAlt_alt_fields o 0 f (by simp [hb]) (by simp [hl, Lay.omen, Lay.prototype])⟩

/-- THEOREM (721.3a): casting an omen card as an Omen, only the alternative characteristics are
evaluated to see if it can be cast. -/
theorem omen_only_alt_evaluated (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) (o : GO) (n f : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hh : findHand s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder j) j = some o)
    (_hl : o.lay = Lay.omen) (hb : o.alt = [f]) (hk : s.cc.c.ps.s.g.faceCh j = 1)
    (hc : let prepared := faceIn s j 1
      let g := prepared.cc.c.ps.s.g
      let player := castPl g prepared.cc.c.ps.holder j
      choiceOK (resolutionCastRules (ckR R (o.showAlt 1)) g player j f.name)
        g legal j f.name md x tg = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg) = s :=
  chosen_evaluated R ctr cpy dest tgt legal X a s j md x tg o n f 0 hd ho hn hh hk (by simp [hb]) hc

/-- THEOREM (721.3b): while on the stack as an Omen, the spell has only its alternative
characteristics. -/
theorem omen_spell_alt_only (g : Game) (o : GO) (f : SB.Perm) (hb : o.alt = [f]) (hl : o.lay = Lay.omen) :
    (((({ o.showAlt 1 with zone := Zone.stack, p := ({ (wear f o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt 1) }).reborn } : GO)) ∈ (toStack g (o.showAlt 1)).objs)) ∧
    (({ (wear f o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt 1) }).reborn).name = f.name :=
  ⟨by simpa [GO.castAlternate, hl, Lay.omen, Lay.prototype] using spell_has_chosen g o 0 f (by simp [hb]), by simp [wear]⟩

/-- THEOREM (721.4): in every zone except the stack, and on the stack when not cast as an Omen, an
omen card has only its normal characteristics: (a) the Omen spell leaving the stack for any zone but
the battlefield (an Omen is never a permanent spell) becomes an object with exactly the normal set;
(b) cast normally, the set in use is the normal one; (c) a cast that fails leaves the card as it was. -/
theorem omen_normal_elsewhere (g : Game) (t : Nat) (z : Zone) (o : GO) (n : SB.Perm)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hn : o.nrm = some n)
    (_hl : o.lay = Lay.omen) (hz : z ≠ .battlefield) :
    ({ o with zone := z, token := o.token || (o.copy && z == .battlefield),
              p := wear n (({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o z, ts := g.fresh }).reborn) } ∈ (moveStackObj g t z).objs) ∧
    (wear n (({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o z, ts := g.fresh }).reborn)).name = n.name ∧
    (o.showAlt 0).p = wear n o.p :=
  ⟨off_stack_normal g t z o n hf hn hz, rfl, showAlt_zero o n hn (by simp [_hl, Lay.omen, Lay.fuse])⟩

/-- THEOREM (721.3c + 721.2b): if an Omen spell is copied, the copy is also an Omen, with the
alternative characteristics in use; the alternative set is among the values copied. -/
theorem omen_copy (s : WG) (c : Option Nat) (o : GO) (hl : o.lay = Lay.omen) (hu : o.altUp = true)
    (faceUp : downNow s.g o.p.id = false) :
    (CR.CopySpellLoop.copyObj s c o).lay = Lay.omen ∧ (CR.CopySpellLoop.copyObj s c o).altUp = true ∧
    (CR.CopySpellLoop.copyObj s c o).p.name = o.p.name ∧ (CR.CopySpellLoop.copyObj s c o).alt = o.alt :=
  have values := copy_keeps_sets s c o faceUp
  ⟨values.2.2.1.trans hl, values.2.2.2.2.trans hu, values.2.2.2.1, values.2.1⟩

/-- ("has an Omen", a definition: not counted) an object "has an Omen" whether or not it currently uses it. -/
theorem has_omen_always (g : Game) (o : GO) (k : Nat) (hl : o.lay = Lay.omen) :
    (o.showAlt k).lay = Lay.omen ∧ (o.showAlt k).alt = o.alt ∧
    (∃ x ∈ (toStack g o).objs, x.p.id = g.fresh ∧ x.lay = Lay.omen ∧ x.alt = o.alt) :=
  ⟨(showAlt_data o k).2.2.1.trans hl, (showAlt_data o k).2.1,
   by obtain ⟨x, hx, hi, _, ha, hy⟩ := toStack_keeps_data g o; exact ⟨x, hx, hi, hy.trans hl, ha⟩⟩

/-! ## 719 prototype cards -/

/-- THEOREM (719.3): as a player casts a prototype card they choose whether they cast it normally or
as a prototyped spell: either choice is accepted by the loop. -/
theorem prototype_choice (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n f : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.prototype) (hb : o.alt = [f]) (hk : s.cc.c.ps.s.g.faceCh j = k) (h1 : k ≤ 1) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j k) (.castC j md x tg alt adds dv fd)) :=
  two_choices R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n f k hd ho hn (Or.inr (Or.inr hl)) hb hk h1

/-- 719.2a and 719.3b: the casting loop puts the selected
prototype characteristics on the stack. A resolving spell carries its cost
key and printed profiles onto the battlefield, and a spell copy retains them. -/
theorem prototype_spell_and_permanent (g g' : Game) (t : Nat) (o sp : GO) (f : SB.Perm) (hb : o.alt = [f])
    (hf : g'.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some sp) (hcp : g'.entCp sp = 0) (s : WG) (c : Option Nat)
    (faceUp : downNow s.g sp.p.id = false) :
    (((({ o.showAlt 1 with zone := Zone.stack, p := ({ (wear (o.castAlternate f) o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt 1) }).reborn } : GO)) ∈ (toStack g (o.showAlt 1)).objs)) ∧
    (∃ x ∈ (moveStackObj g' t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g'.fresh ∧ x.p.name = sp.p.name ∧
      x.nrm = sp.nrm ∧ x.alt = sp.alt ∧ x.lay = sp.lay) ∧
    ((CR.CopySpellLoop.copyObj s c sp).alt = sp.alt ∧ (CR.CopySpellLoop.copyObj s c sp).p.name = sp.p.name) :=
  have values := copy_keeps_sets s c sp faceUp
  ⟨spell_has_chosen g o 0 f (by simp [hb]), onto_bf_keeps g' t sp hf hcp, values.2.1, values.2.2.2.1⟩

/-- 719.2 and 719.5: the displayed stats and color come from the
prototype inset, and the rest of the printed record comes from the card. -/
theorem prototype_uses_inset_stats (o : GO) (normal inset : SB.Perm)
    (layout : o.lay = Lay.prototype) (base : o.nrm = some normal) (alt : o.alt = [inset]) :
    (o.showAlt 1).p = wear (prototypePrinted normal inset) o.p := by
  simp [GO.showAlt, GO.castAlternate, layout, base, alt]

/-- 702.160a: prototype selects a printed mana cost without adding an
entry to the spell's alternative-cost choices. -/
theorem prototype_uses_printed_mana_cost : ckTable ckPrototype = none := by
  rfl

#guard
  let normal : SB.Perm :=
    { id := 1, name := 30, ctrl := 0, tough := 6, power := 6, damage := 0, dt := false,
      legend := true, ctype := 2 ^ SB.CT.artifact, creatureOrBattle := true, sup := 4,
      kwp := [(ckPrototype, 2)] }
  let inset : SB.Perm :=
    { normal with name := 31, power := 2, tough := 3, color := 4, legend := false, sup := 0,
                  ctype := 0, creatureOrBattle := false }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let card : GO := { zone := .hand, p := normal, nrm := some normal, alt := [inset], lay := Lay.prototype }
  let tableType (key : Nat) : TyV :=
    if key == 30 then ⟨2 ^ SB.CT.artifact, true, [7]⟩ else ⟨0, false, []⟩
  let board : Game := { objs := [card], pls := [player, player], fresh := 2,
                        faceCh := fun _ => 1, tbase := tableType }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun name => { colored := {}, generic := if name == 31 then 2 else 6 },
      alts := fun name => if name == 31 then [{ colored := {}, generic := 1 }] else [],
      sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true }
  let ps : PS := { s := { g := board }, active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{ c := 2 }, {}] } } }
  let step := fcstepF rules (fun _ => none) (fun _ => none)
    (fun _ => .battlefield) (fun _ => []) (fun _ _ => true) {} false
  let after := step start (.castC 1 0 0 [])
  let failed := step { start with cc.c.ps.s.g.faceCh := fun _ => 0 } (.castC 1 0 0 [])
  let alternate := step start (.castC 1 0 0 [] (some 0))
  let refused := step start (.castC 1 0 0 [] (some 1))
  let free := step { start with cc.c.ps.s.g.objs := [{ card with zone := .exile }],
                                cc.c.ps.s.g.fcast := [(0, 1, none)] } (.castC 1 0 0 [])
  let check (g : Game) (o : GO) : Bool :=
    let ty := tyGT g o
    o.p.name == 31 && o.p.legend && o.p.sup == 4 && colNow g o.p == 4 &&
      ty.ctype == 2 ^ SB.CT.artifact && ty.cre && ty.subs == [7] &&
      o.p.cpt == some (2, 3) &&
      (Gm.abNow (fun name => if name == 30 then [1] else [2]) g o.p : List Nat) == [1]
  let resolved := step (step after (.m .pass)) (.m .pass)
  let stackGame := after.cc.c.ps.s.g
  let permanentGame := resolved.cc.c.ps.s.g
  failed.cc.c.ps.s.g.fresh == 2 && refused.cc.c.ps.s.g.fresh == 2 &&
    (alternate.cc.c.pools.head?).any (·.c == 1) &&
    (objById alternate.cc.c.ps.s.g 2).any (check alternate.cc.c.ps.s.g) &&
    (free.cc.c.pools.head?).any (·.c == 2) &&
    (objById free.cc.c.ps.s.g 2).any (check free.cc.c.ps.s.g) &&
    namesMatch stackGame 31 30 && namesMatch permanentGame 31 30 &&
    (after.cc.c.pools.head?).any (·.c == 0) &&
    (objById stackGame 2).any (fun o => o.zone == .stack && check stackGame o) &&
    (objById permanentGame 3).any (fun o => onBf o && check permanentGame o)

/-! ## 723 preparation cards -/

/-- THEOREM (723.3 + 723.4): a preparation card can't be cast using the alternative characteristics
of its inset frame: the loop refuses every such choice; so (723.4) the card is only ever cast with
its normal set in use. -/
theorem prepare_never_alt (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.prepare) :
    (∀ k, s.cc.c.ps.s.g.faceCh j = k + 1 → fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) = s) ∧
    (s.cc.c.ps.s.g.faceCh j = 0 → fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
        faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j 0) (.castC j md x tg alt adds dv fd)) ∧
      (o.showAlt 0).p = wear n o.p) := by
  refine ⟨fun k hk => ?_, fun hk => ⟨?_, showAlt_zero o n hn (by simp [hl, Lay.prepare, Lay.fuse])⟩⟩
  · exact cast_refused R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn
      (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.prepare, Lay.tdfc])
      (by simp [announcedFace, faceOK, hk, hl, Lay.prepare, Lay.tdfc, Lay.split, Lay.fuse, Lay.mdfc, Lay.adventure, Lay.omen, Lay.prototype])
  · rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.prepare, Lay.tdfc])]
    rw [show announcedFace s j o fd = 0 by simp [announcedFace, hl, hk, Lay.prepare, Lay.tdfc, Lay.mdfc]]
    have : faceOK false o 0 = true := by simp [faceOK, hl, Lay.prepare, Lay.split, Lay.fuse]
    simp [this]

/-- THEOREM (723.2b; the phrase "has a prepare spell" is a definition, not counted): an object has a prepare spell whether or not anything uses it, and
the prepare spell's characteristics are among the values copied. -/
theorem has_prepare_always (g : Game) (o : GO) (k : Nat) (hl : o.lay = Lay.prepare) (s : WG) (c : Option Nat)
    (faceUp : downNow s.g o.p.id = false) :
    (o.showAlt k).lay = Lay.prepare ∧ (o.showAlt k).alt = o.alt ∧
    (∃ x ∈ (toStack g o).objs, x.p.id = g.fresh ∧ x.lay = Lay.prepare ∧ x.alt = o.alt) ∧
    (CR.CopySpellLoop.copyObj s c o).alt = o.alt ∧ (CR.CopySpellLoop.copyObj s c o).lay = Lay.prepare :=
  have values := copy_keeps_sets s c o faceUp
  ⟨(showAlt_data o k).2.2.1.trans hl, (showAlt_data o k).2.1,
   by obtain ⟨x, hx, hi, _, ha, hy⟩ := toStack_keeps_data g o; exact ⟨x, hx, hi, hy.trans hl, ha⟩, values.2.1, values.2.2.1.trans hl⟩

/-- 723.2a: select the inset characteristics independently of the
characteristics currently displayed by the preparation card. -/
def prepareProfile (g : Game) (o : GO) : Option SB.Perm :=
  prepareSpellProfile g o

theorem prepareProfile_faceUp (g : Game) (o : GO) (layout : (CR.CovW1_K11.insetNow g o).1 = Lay.prepare) :
    prepareProfile g o = (CR.CovW1_K11.insetNow g o).2 := by
  simp [prepareProfile, prepareSpellProfile, ReplGame.prepareProfileForEntry, layout]

def preparedDesignation : SB.Desig := CR.PrepareOne.designation

def isPrepared (g : Game) (id : Nat) : Bool :=
  (findBf g id).any (fun o => o.p.des.contains preparedDesignation)

def canPrepare (g : Game) (id : Nat) : Bool := prepareEntryEligible g id

/-- 723.3a and 723.3c: mark the permanent and create its inset copy. -/
def gainPreparedDesignation (id : Nat) : EffI :=
  .look (fun g => if canPrepare g id then 1 else 0) fun allowed =>
    if allowed = 1 then prepareNewPermanent id else .prims 0 []

/-- An effect can put a card onto the battlefield prepared. The designation
and the copy attach to the object created by that move. -/
def putCardPrepared (id : Nat) : EffI :=
  .bind (.move id .battlefield) gainPreparedDesignation

def losePreparedDesignation (id : Nat) : EffI := .desig id preparedDesignation false

theorem gainPreparedDesignation_refused (g : Game) (id : Nat)
    (blocked : canPrepare g id = false) : (gainPreparedDesignation id).run g = g := by
  simp [gainPreparedDesignation, blocked, EffI.run, runPrims]

theorem gainPreparedDesignation_marks (g : Game) (id : Nat)
    (eligible : canPrepare g id = true) :
    isPrepared ((gainPreparedDesignation id).run g) id = true := by
  let changeObject (o : GO) := { o with p := desF preparedDesignation true o.p }
  have kept (o : GO) : (changeObject o).p.id = o.p.id ∧ (changeObject o).zone = o.zone :=
    ⟨desF_id _ _ _, rfl⟩
  simp only [gainPreparedDesignation, prepareNewPermanent, ReplGame.prepareArrivedPermanent, eligible, ite_true, EffI.run, isPrepared, PrepareOne.ensureCopy_findBf]
  change (CR.CovW0_K25.objAt (onObj g id changeObject) id).any
    (fun o => o.p.des.contains preparedDesignation) = true
  rw [CR.CovW0_K25.objAt_onObj _ _ _ kept]
  cases found : CR.CovW0_K25.objAt g id with
  | none =>
    change (CR.CovW0_K25.objAt g id).any _ = true at eligible
    simp [found] at eligible
  | some o =>
    simp only [Option.map_some, Option.any_some, changeObject, desF, if_true]
    split <;> simp_all

theorem prepared_cannot_gain_again (g : Game) (id : Nat) (prepared : isPrepared g id = true) :
    (gainPreparedDesignation id).run g = g := by
  apply gainPreparedDesignation_refused
  unfold isPrepared preparedDesignation at prepared
  unfold canPrepare prepareEntryEligible ReplGame.intrinsicPrepareEligible
  cases found : findBf g id <;> simp_all

theorem losePreparedDesignation_clears (g : Game) (id : Nat) :
    isPrepared ((losePreparedDesignation id).run g) id = false := by
  let changeObject (o : GO) := { o with p := desF preparedDesignation false o.p }
  have kept (o : GO) : (changeObject o).p.id = o.p.id ∧ (changeObject o).zone = o.zone :=
    ⟨desF_id _ _ _, rfl⟩
  unfold isPrepared losePreparedDesignation
  change (CR.CovW0_K25.objAt (onObj g id changeObject) id).any
    (fun o => o.p.des.contains preparedDesignation) = false
  rw [CR.CovW0_K25.objAt_onObj _ _ _ kept]
  cases CR.CovW0_K25.objAt g id <;> simp [changeObject, desF]

/-- A cast of the linked exile copy commits the designation change through
the same checked cast transaction as the move and mana payment. -/
theorem prepared_cast_followup (R : Rules) (g : Game) (pl card name source : Nat) (alt : Option Nat)
    (linked : (objById g card).bind GO.prepareSource = some source) :
    graveCastRequired R g pl card name alt = some (.prepared source) ∧
      graveCastPaymentChoice g pl card (some (.prepared source)) = some source ∧
      graveCastPayment R g pl source (.prepared source) = some (losePreparedDesignation source) := by
  simp [graveCastRequired, linked, graveCastPaymentChoice, graveCastPayment,
    losePreparedDesignation, preparedDesignation]

#guard
  let body : SB.Perm :=
    { id := 1, name := 10, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false }
  let inset := { body with name := 11, ctype := 2 ^ SB.CT.sorcery }
  let permanent : GO :=
    { zone := .battlefield, p := body, lay := Lay.prepare, nrm := some body, alt := [inset] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let board : Game := { objs := [permanent], pls := [player, player, player, player], fresh := 2 }
  let entered := (putCardPrepared 1).run { board with objs := [{ permanent with zone := .hand }] }
  let prepared := (gainPreparedDesignation 1).run board
  let priority : PS := { s := { g := prepared }, active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [{ c := 1 }, {}, {}, {}] } } }
  let rules : Rules :=
    { table := ⟨4, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun _ => { colored := {}, generic := 1 }, sorc := fun _ => true
      ab := fun _ => [], mab := fun _ => [], main := true }
  let cast := fcstepF rules (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false
  let unpaid := cast { start with cc.c.pools := [{}, {}, {}, {}] } (.castC 2 0 0 [])
  let paid := cast start (.castC 2 0 0 [])
  let legacy := cast start (.m (.cast 0 2))
  let teamBoard := { prepared with
    team := some (fun seat => seat / 2), sharedTurnOption := true
    objs := prepared.objs.map fun o => if o.p.id == 1 then { o with p.ctrl := 1 } else o }
  let teammate := cast
    { start with cc.c.ps.s.g := teamBoard, cc.c.pools := [{}, { c := 1 }, {}, {}] }
    (.castC 2 0 0 [])
  teammate.cc.c.ps.s.stack == [(3, 0)] &&
    (objById teammate.cc.c.ps.s.g 3).any (fun o => o.p.ctrl == 1) &&
    isPrepared entered 2 && (objById entered 3).any (fun o => o.prepareSource == some 2) &&
    isPrepared legacy.cc.c.ps.s.g 1 && legacy.cc.c.ps.s.stack.isEmpty &&
    isPrepared unpaid.cc.c.ps.s.g 1 && unpaid.cc.c.ps.s.stack.isEmpty &&
    paid.cc.c.ps.s.stack == [(3, 0)] && !isPrepared paid.cc.c.ps.s.g 1 &&
    (objById paid.cc.c.ps.s.g 3).any (fun o => o.copy && o.p.name == 11)

end CR.CovR96b

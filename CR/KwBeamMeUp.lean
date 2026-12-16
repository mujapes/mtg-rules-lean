import CR.CastSacCost
import CR.GameValidAllP6

/-!
# 702.196 Beam me up

702.196a: cast from the graveyard (an instant or sorcery) paying [cost] and returning a creature you
control to its owner's hand instead of the mana cost; exile it instead if it would leave the stack
(the same mark as flashback). The casting loop requires the chosen creature before opening the
priority window. The card data's `canBeam` applies the restriction in 702.196b.
-/

namespace CR.Gm
open CR.CastSacCost

/-- the beam me up return part: exactly one creature pl controls that can be beamed up -/
def beamOK (canBeam : GO → Bool) (g : Game) (pl : Nat) (ids : List Nat) : Bool := returnOK g pl ids canBeam

/-- THEOREM (702.196a): the return part is exactly one creature the caster controls -/
theorem beam_one (canBeam) (g : Game) (pl : Nat) (ids : List Nat) (h : beamOK canBeam g pl ids = true) :
    ∃ i o, ids = [i] ∧ findBf g i = some o ∧ o.p.ctrl = pl ∧ o.p.isCreature = true ∧ canBeam o = true := by
  unfold beamOK returnOK at h
  split at h
  · rename_i i
    cases hf : findBf g i with
    | none => simp [hf] at h
    | some o => simp [hf] at h; exact ⟨i, o, rfl, hf, h.1.1, h.1.2, h.2⟩
  · simp at h

/-- THEOREM (702.196b): a creature that can't be beamed up never pays the return part -/
theorem beam_cant (canBeam) (g : Game) (pl i : Nat) (o : GO) (hf : findBf g i = some o) (hc : canBeam o = false) :
    beamOK canBeam g pl [i] = false := by
  simp [beamOK, returnOK, hf, hc]


/-! ## Generic return-cost helpers

A beam me up card's xret is `beamX` (the chosen return, read by `pick` from the game's inputs, kept
only if it is one creature that can be beamed up); its gyc row is (some alt, true): castable from the
graveyard for the beam cost and exiled instead when it leaves the stack (ext 11 via gyMark, read by exZ). -/

/-- card data for Rules.xret: the chosen ids if they are exactly one creature that can be beamed up -/
def beamX (canBeam : GO → Bool) (pick : Game → Nat → List Nat) (g : Game) (sp : Nat) : List Nat :=
  match pick g sp with
  | [i] => if (findBf g i).any (fun o => o.p.isCreature && canBeam o) then [i] else []
  | _ => []

/-- THEOREM (702.196a/b): the return part is nothing or exactly one creature that can be beamed up -/
theorem beamX_one (canBeam pick) (g : Game) (sp : Nat) :
    beamX canBeam pick g sp = [] ∨ ∃ i o, beamX canBeam pick g sp = [i] ∧ findBf g i = some o ∧
      o.p.isCreature = true ∧ canBeam o = true := by
  unfold beamX; split
  · rename_i i _
    split
    · rename_i h
      cases hf : findBf g i with
      | none => simp [hf] at h
      | some o => simp [hf] at h; exact Or.inr ⟨i, o, rfl, hf, h.1, h.2⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- THEOREM (702.196a on the loop): the cast returns at most one permanent, the caster's, and only a
creature that could be beamed up (xrList keeps only what the caster controls) -/
theorem beam_loop_one (R : GameValid.Rules) (canBeam pick) (hR : R.xret = beamX canBeam pick) (pl : Nat) (c c' : CS) :
    (GameValid.xrList R pl c c').length ≤ 1 := by
  unfold GameValid.xrList; rw [hR]
  rcases beamX_one canBeam pick c.ps.s.g c.ps.s.g.fresh with h | ⟨i, o, h, -⟩ <;> rw [h]
  · simp
  · simp only [List.filter]; split <;> simp

/-- THEOREM (702.196a "exile it instead"): cast through its graveyard permission, the cast marks the
new spell (id g.fresh) in ext 11, so exZ sends it to exile whatever zone it would go to -/
theorem beam_exiled (R : GameValid.Rules) (g : Game) (pl i nm : Nat) (alt : Option Nat)
    (hg : R.gyc nm = some (alt, true)) (hu : GameValidAll.gyUse R g pl i = true)
    (automatic : GameValidAll.graveCastChoice g pl i = none) (z : Zone) :
    GameValidAll.gxOf R g pl i nm alt = some (pl, i, true) ∧
    GameValidStack.exZ (GameValidAll.gyMark (some (pl, i, true)) g) g.fresh z = .exile := by
  refine ⟨by simp [GameValidAll.gxOf, GameValidAll.gyPermissionAtCost, automatic, hu, hg], ?_⟩
  simp [GameValidStack.exZ, GameValidAll.gyMark]

open CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 702.196a/b: accepting a Beam me up cast requires a chosen
creature that the caster can return as its cost. -/
theorem beam_cast_demands_return (R ctr cpy dest tgt legal X ap pl card choice cc)
    (success : (fcCastAct R ctr cpy dest tgt legal X ap pl card (some .beam) choice cc).isSome = true) :
    ∃ id, choice = some id ∧
      let cast := capply R ctr cpy dest tgt legal X (.t (.base (.cast pl card))) cc
      beamReturnOK R cast.c.ps.s.g pl id = true := by
  cases choice with
  | none => simp [fcCastAct] at success
  | some id =>
    refine ⟨id, rfl, ?_⟩
    let cast := capply R ctr cpy dest tgt legal X (.t (.base (.cast pl card))) cc
    change beamReturnOK R cast.c.ps.s.g pl id = true
    cases eligible : beamReturnOK R cast.c.ps.s.g pl id
    · have state : capply R ctr cpy dest tgt legal X (.t (.base (.cast pl card))) cc = cast := rfl
      simp [fcCastAct, state, graveCastPayment, eligible] at success
    · rfl

#guard
  let spell : SB.Perm :=
    { id := 1, name := 20, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.instant }
  let creature : SB.Perm :=
    { spell with id := 2, name := 21, ctype := 1 <<< SB.CT.creature, creatureOrBattle := true, tough := 2 }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 4, 0, {}⟩, sorc := fun _ => false, ab := fun _ => [], mab := fun _ => [],
      main := true, beam := fun n => if n == 20 then some 0 else none,
      gyc := fun n => if n == 20 then some (some 0, true) else none,
      alts := fun n => if n == 20 then [⟨{}, 2, 0, {}⟩] else [] }
  let step (r : Rules) := gstep r (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false
  let start (choice : Bool) (controller : Nat) (source : Zone) (ctype : Nat) : FC :=
    let board : Game :=
      { objs := [{ zone := source, p := { spell with ctype := ctype } },
                 { zone := .battlefield, owner := 1, p := { creature with ctrl := controller } }]
        pls := [player, player], fresh := 3
        ext := fun tag => if tag == beamChoiceTag && choice then [[0, 1, 2]] else []
        tbase := fun n => if n == 20 then ⟨ctype, false, []⟩ else ⟨creature.ctype, true, []⟩ }
    { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := board }, active := 0, holder := 0, passes := 0 }
        pools := [{ c := 2 }, {}] } } }
  let withRows (s : FC) (tag : Nat) (rows : List (List Int)) : FC :=
    let board := s.cc.c.ps.s.g
    let board := { board with ext := fun k => if k == tag then rows else board.ext k }
    { s with cc := { s.cc with c := setGame board s.cc.c } }
  let proposal := FIn.castC 1 0 0 [] (some 0)
  let cast := step rules (start true 0 .graveyard spell.ctype) proposal
  let g := cast.cc.c.ps.s.g
  let resolved := (step rules (step rules cast (.m .pass)) (.m .pass)).cc.c.ps.s.g
  let rejected (state : FC) :=
    let game := state.cc.c.ps.s.g
    game.fresh == 3 && state.cc.c.ps.s.stack.isEmpty &&
      (state.cc.c.pools.head?).any (·.c == 2) && (game.ext 11).isEmpty
  let denied := withRows (start true 0 .graveyard spell.ctype) ReplGame.rTag
    [[-1, 0, 6, 2, ReplGame.zc .battlefield, ReplGame.zc .hand, 11, 0, 0, -1, 0]]
  let other := withRows (start false 0 .graveyard spell.ctype) extraGraveCastTag [[0, 1, 0, 0]]
  let other := step rules (withRows other graveCastChoiceTag [[0, 1, 0]]) proposal
  cast.cc.c.ps.s.stack == [(3, 0)] &&
    (objById g 4).any (fun o => o.zone == .hand && o.owner == 1 && o.p.name == 21) &&
    (objById resolved 5).any (fun o => o.zone == .exile && o.p.name == 20) &&
    rejected (step rules (start false 0 .graveyard spell.ctype) proposal) &&
    rejected (step rules (start true 1 .graveyard spell.ctype) proposal) &&
    rejected (step rules (start true 0 .hand spell.ctype) proposal) &&
    rejected (step rules (start true 0 .graveyard (1 <<< SB.CT.enchantment)) proposal) &&
    rejected (step { rules with canBeam := fun _ _ => false } (start true 0 .graveyard spell.ctype) proposal) &&
    rejected (step rules denied proposal) &&
    other.cc.c.ps.s.stack == [(3, 0)] && (other.cc.c.ps.s.g.ext 11).isEmpty &&
    (objById other.cc.c.ps.s.g 2).any (·.zone == .battlefield)

end CR.Gm

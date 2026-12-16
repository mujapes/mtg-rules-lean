import CR.ExtStore
import CR.CovW1b_K14
import CR.GameValidStackP3
/-!
# R33 core pass (b): sacrifice as a cast cost part, on the loop (601.2h, 701.21a);
# emerge (702.119a), casualty (702.153a), bargain (702.166a) as leaves on it

The loop's cast move (Move.apply .cast) is `xsCast R pl c (Gm.cast ...)`: when the cast goes through
(a new object exists), the caster sacrifices `xsList R pl c c'` = the permanents `R.xsac` names for the
spell that got id `c.ps.s.g.fresh`, keeping only those the caster controls. Every loop invariant was
proved once for it (sacAll: Inv, Valid₆, seats, priority, P/T rule, the outside / free-cast / delayed /
announcement / entry / control relations; GameValidStack*, SeatOKP2, *Run*).

Here: the choice is a record (Game.ext tag 7, rows [spell id, permanent ids...]); `xsacExt` reads
it and is the card-data value of Rules.xsac. The keyword conditions (which permanents may be chosen)
are card-data predicates checked by the cast's legality (Rules.cred / costChoiceOK side), stated here.
-/
namespace CR.CastSacCost
open CR CR.Gm CR.GameValid CR.Ext

def xsTag : Nat := 7

/-- the permanents chosen for spell sp (601.2b/601.2h), from the record -/
def xsacExt (g : Game) (sp : Nat) : List Nat :=
  ((get g xsTag).find? (fun r => r.head? == some (sp : Int))).map (fun r => (r.drop 1).map Int.toNat) |>.getD []

/-- record the choice for the spell about to get id g.fresh (bookkeeping only) -/
def choose (g : Game) (ids : List Nat) : Game := put g xsTag ((g.fresh : Int) :: ids.map (fun i : Nat => (i : Int)))

/-- THEOREM: the recorded choice is read back for that spell (first record wins) -/
theorem choose_read (g : Game) (ids : List Nat) (h : (get g xsTag).find? (fun r => r.head? == some (g.fresh : Int)) = none) :
    xsacExt (choose g ids) g.fresh = ids := by
  simp only [xsacExt, choose, get_put, List.find?_append, h, Option.none_or]
  simp [List.map_map, Function.comp_def]

/-- THEOREM: the cast cost part only sacrifices what the caster controls (601.2h: you pay your own costs) -/
theorem xsList_ctrl (R : Rules) (pl : Nat) (c c' : CS) (i : Nat) (h : i ∈ xsList R pl c c') :
    ∃ o, findBf c'.ps.s.g i = some o ∧ o.p.ctrl = pl := by
  obtain ⟨_, hi⟩ := List.mem_filter.mp h
  revert hi; cases hf : findBf c'.ps.s.g i with
  | none => simp
  | some o => intro hi; exact ⟨o, rfl, by simpa using hi⟩

/-- THEOREM: a cast that does not go through sacrifices nothing (601.2: the cost is paid only by a cast) -/
theorem refused_no_sac (R : Rules) (pl : Nat) (c c' : CS) (h : c'.ps.s.g.fresh = c.ps.s.g.fresh) :
    xsCast R pl c c' = c' := by simp [xsCast, h]

/-- THEOREM: a spell with no sacrifice cost part is cast exactly as before R33 -/
theorem none_chosen (R : Rules) (pl : Nat) (c c' : CS) (h : R.xsac c.ps.s.g c.ps.s.g.fresh = [])
    (he : R.xexi c.ps.s.g c.ps.s.g.fresh = []) (hr : R.xret c.ps.s.g c.ps.s.g.fresh = []) : xsCast R pl c c' = c' := by
  unfold xsCast xsList xrList; rw [h, he, hr]; split
  · rfl
  · simp only [exileCastCosts_nil]
    rfl

/-- THEOREM: otherwise the cast's game is the caster's sacrifices of the chosen permanents (701.21a) -/
theorem xsCast_go (R : Rules) (pl : Nat) (c c' : CS) (h : c'.ps.s.g.fresh ≠ c.ps.s.g.fresh) :
    (xsCast R pl c c').ps.s.g = exileCastCosts pl c.ps.s.g.fresh (retAll (sacAll c'.ps.s.g (xsList R pl c c')) (xrList R pl c c')) (R.xexi c.ps.s.g c.ps.s.g.fresh) := by
  simp [xsCast, h]

/-! ## the keywords (card data: which permanents may be chosen) -/

/-- 702.119a emerge: one creature; the total cost is reduced by its mana value (a Rules.cred value) -/
def emergeOK (g : Game) (pl : Nat) (ids : List Nat) : Bool :=
  match ids with
  | [i] => (findBf g i).any (fun o => o.p.ctrl == pl && o.p.isCreature)
  | _ => false

def emergeRed (mv : Nat → Nat) (g : Game) (sp : Nat) : Nat :=
  match xsacExt g sp with
  | [i] => ((findBf g i).map (fun o => mv o.p.name)).getD 0
  | _ => 0

/-- 702.153a casualty N: at most one creature with power N or greater -/
def casualtyOK (n : Nat) (g : Game) (pl : Nat) (ids : List Nat) : Bool :=
  match ids with
  | [] => true
  | [i] => (findBf g i).any (fun o => o.p.ctrl == pl && o.p.isCreature && decide ((n : Int) ≤ o.p.power))
  | _ => false

/-- 702.166a bargain: at most one artifact, enchantment or token -/
def bargainOK (g : Game) (pl : Nat) (ids : List Nat) : Bool :=
  match ids with
  | [] => true
  | [i] => (findBf g i).any (fun o => o.p.ctrl == pl && (o.p.hasType SB.CT.artifact || o.p.hasType SB.CT.enchantment || CovW1b_K14.mergedPermanentIsToken g o))
  | _ => false

/-- THEOREM (702.119a): emerge sacrifices exactly one creature -/
theorem emerge_one (g : Game) (pl : Nat) (ids : List Nat) (h : emergeOK g pl ids = true) : ids.length = 1 := by
  unfold emergeOK at h; split at h
  · rfl
  · cases h

/-- THEOREM (702.153a, 702.166a): casualty and bargain are optional: choosing nothing is always legal -/
theorem casualty_none (n : Nat) (g : Game) (pl : Nat) : casualtyOK n g pl [] = true := rfl
theorem bargain_none (g : Game) (pl : Nat) : bargainOK g pl [] = true := rfl

/-- THEOREM (702.153a): a casualty creature has at least the stated power -/
theorem casualty_power (n : Nat) (g : Game) (pl i : Nat) (h : casualtyOK n g pl [i] = true) :
    ∃ o, findBf g i = some o ∧ (n : Int) ≤ o.p.power := by
  have h : (findBf g i).any (fun o => o.p.ctrl == pl && o.p.isCreature && decide ((n : Int) ≤ o.p.power)) = true := h
  cases hf : findBf g i with
  | none => rw [hf] at h; cases h
  | some o => rw [hf] at h; simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨o, rfl, h.2⟩

/-! ## 702.188a web-slinging, 702.190a sneak: return a creature you control to its owner's hand (Rules.xret) -/

/-- web-slinging / sneak: exactly one creature the caster controls (sneak: an unblocked attacker, read by card data) -/
def returnOK (g : Game) (pl : Nat) (ids : List Nat) (extra : GO → Bool := fun _ => true) : Bool :=
  match ids with
  | [i] => (findBf g i).any (fun o => o.p.ctrl == pl && o.p.isCreature && extra o)
  | _ => false

/-- THEOREM: a returned permanent the caster controls is no longer on the battlefield under that id -/
theorem retBf_gone (g : Game) (i : Nat) (hv : (g.objs.map (·.p.id)).Nodup) : findBf (retBf g i) i = none := by
  unfold retBf; split
  · assumption
  · rename_i o ho
    simp only [findBf, List.find?_eq_none]
    intro x hx
    simp only [dropTok, List.mem_filter] at hx
    unfold moveBf at hx; rw [ho] at hx
    rcases List.mem_append.mp hx.1 with h | h
    · have := (List.mem_filter.mp h).2
      simp only [bne_iff_ne, ne_eq] at this
      simp [this]
    · simp only [List.mem_singleton] at h; subst h; simp [onBf]

/-! ## 702.66a delve: exile cards from your graveyard as the cast cost part Rules.xexi -/

/-- the cards chosen to delve: distinct cards pl owns in a graveyard, at most the generic part n -/
def delveOK (g : Game) (pl n : Nat) (ids : List Nat) : Bool :=
  decide ids.Nodup && decide (ids.length ≤ n) && ids.all (fun i => g.objs.any (fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl))

/-- 702.66a: each exiled card pays {1} of the generic part (a Rules.cred value) -/
def delveRed (ids : List Nat) : Nat := ids.length

/-- THEOREM (702.66a): delve never pays more than the generic part -/
theorem delve_le (g : Game) (pl n : Nat) (ids : List Nat) (h : delveOK g pl n ids = true) : delveRed ids ≤ n := by
  simp only [delveOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

/-- THEOREM: exiling no card changes nothing -/
theorem exGy_nil (pl : Nat) (g : Game) : exGy pl g [] = g := rfl

/-- THEOREM (400.7): the exile is a zone change only of a card the caster owns in a graveyard -/
theorem exQ_spec (pl i : Nat) (o : GO) (h : exQ pl i o = true) : o.p.id = i ∧ o.zone = .graveyard ∧ o.owner = pl := by
  simp only [exQ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

private def linkedCostFixture : CS :=
  let card (id : Nat) (zone : Zone) : GO :=
    let p : SB.Perm :=
      { id := id, ctrl := 0, name := id, tough := 2, damage := 0, dt := false,
        legend := false, creatureOrBattle := true }
    { zone := zone, p := p }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game := { objs := [card 1 .hand, card 2 .graveyard, card 3 .exile]
                    pls := [player], fresh := 4 }
  { ps := { s := { g := g }, active := 0, holder := 0, passes := 0 }, pools := [{}] }

private def linkedCostRules : Rules :=
  { table := ⟨1, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
    cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false, ab := fun _ => [], mab := fun _ => [],
    main := true, xexi := fun _ _ => [2] }

/-- 607.2q: the permanent remembers the card exiled as its spell's
cost. Existing exiled cards and other spell links do not follow it. -/
theorem paidExileLinkFollowsPermanent :
    let cast := ((Move.cast 0 1).apply linkedCostRules linkedCostFixture).ps.s.g
    let annotated := { cast with links := Linked.record cast.links 4 (.printed 0) 3 }
    let resolved := GameValidStack.moveStackObj annotated 4 .battlefield
    Linked.refs cast.links 4 .castExile = [5] ∧
      Linked.refs resolved.links 6 .castExile = [5] ∧
      Linked.refs resolved.links 6 (.printed 0) = [] := by
  decide

end CR.CastSacCost

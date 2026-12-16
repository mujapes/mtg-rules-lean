import CR.GameValidStackP4
import CR.SeatOKP1
import CR.CovW1b_K14
/-!
# 701.36 populate on the loop (R30, GAPS 329 rest)

R30 hub: `EffI.tokenOf pick` creates a token whose profile is read from the game as the effect
resolves (`pick g`; none = nothing is created). Populate is that instruction with the profile of
the creature token the player chose (the choice is card data / the player's, `ch`), copied
(707.2: copiable values; status, counters, damage, attachments are not copied: `SB.Perm.reborn`)
under the populating player's control.
* populate_none (701.36b): no creature token of yours chosen: nothing happens
* populate_run (701.36a): a chosen creature token you control: exactly one token is created, the copy
* populate_new: the new object is a token on the battlefield with the copied name, controlled by pl,
  with the next id and a `created` event (111.1)
* populate_not_other: a token controlled by another player is never copied
* populate_seatOK: the instruction hands objects only to seats (pl < n)
-/
namespace CR.PopulateLoop
open CR CR.Gm CR.GameValid

/-- 707.2: the copy's profile: the token's copiable values under pl's control, as a new object -/
def tokProf (o : GO) (pl : Nat) : SB.Perm := ({ o.p with ctrl := pl }).reborn

/-- 701.36a: a creature token pl controls on the battlefield -/
def popOK (g : Game) (pl : Nat) (o : GO) : Bool :=
  CovW1b_K14.mergedPermanentIsToken g o && onBf o && o.p.ctrl == pl && o.p.isCreature

/-- the profile populate copies: the chosen id, if it is a creature token pl controls -/
def popPick (pl : Nat) (ch : Game → Option Nat) (g : Game) : Option SB.Perm :=
  (ch g).bind fun i => (g.objs.find? (fun o => o.p.id == i && popOK g pl o)).map (fun o => tokProf o pl)

def populateE (pl : Nat) (ch : Game → Option Nat) : EffI := .tokenOf (popPick pl ch)

/-- THEOREM (701.36b): nothing chosen, or the chosen object is no creature token you control: nothing happens -/
theorem populate_none (pl : Nat) (ch : Game → Option Nat) (g : Game) (h : popPick pl ch g = none) :
    (populateE pl ch).run g = g := by
  simp [populateE, EffI.run, h]

/-- THEOREM (701.36a): a chosen creature token you control: exactly one token, the copy, is created -/
theorem populate_run (pl : Nat) (ch : Game → Option Nat) (g : Game) (i : Nat) (o : GO)
    (hc : ch g = some i) (hf : g.objs.find? (fun o => o.p.id == i && popOK g pl o) = some o) :
    (populateE pl ch).run g = create g (tokProf o pl) := by
  simp [populateE, EffI.run, popPick, hc, hf]

/-- THEOREM (701.36a, 111.1): the new object is a token on the battlefield with the copied name,
pl controls it, it has the next id, and its creation is logged -/
theorem populate_new (pl : Nat) (ch : Game → Option Nat) (g : Game) (i : Nat) (o : GO)
    (hc : ch g = some i) (hf : g.objs.find? (fun o => o.p.id == i && popOK g pl o) = some o) :
    ∃ n ∈ ((populateE pl ch).run g).objs, n.p.id = g.fresh ∧ n.token = true ∧ n.zone = .battlefield ∧
      n.p.name = o.p.name ∧ n.p.ctrl = pl ∧ Event.created g.fresh ∈ ((populateE pl ch).run g).evs := by
  rw [populate_run pl ch g i o hc hf]
  refine ⟨tokE g (tokProf o pl), by simp [create], ?_, ?_, ?_, ?_, ?_, by simp [create]⟩ <;>
    simp [tokE, tokO, tokProf, entO]

/-- THEOREM (701.36a "you control"): an object another player controls is never the copied token -/
theorem populate_not_other (g : Game) (pl : Nat) (o : GO) (h : o.p.ctrl ≠ pl) : popOK g pl o = false := by
  simp [popOK, h]

/-- 110.2/111.2: populate hands the token only to a seat -/
theorem populate_seatOK (n pl : Nat) (ch : Game → Option Nat) (hp : pl < n) : (populateE pl ch).seatOK n := by
  intro g p h
  simp only [popPick, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨i, _, o, _, rfl⟩ := h
  simp [tokProf, hp]

private def populateMergeExample (topToken : Bool) : Game :=
  let root : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false,
      name := 1, creatureOrBattle := true }
  let g : Game := { pls := [], fresh := 3, objs :=
    [{ zone := .battlefield, token := !topToken, p := root },
      { zone := .phased, token := topToken, p := { root with id := 2, name := 2 } }] }
  (CovW1b_K14.mergeStep 1 2 true).run g

example :
    let g := populateMergeExample true
    (popPick 0 (fun _ => some 1) g).map (·.name) = some 2 := by decide

example : (popPick 0 (fun _ => some 1) (populateMergeExample false)).isNone = true := by decide

end CR.PopulateLoop

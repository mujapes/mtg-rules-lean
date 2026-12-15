import CR.GameValidStackP1
/-!
# 702.67 fortify on the loop (R27)

702.67a "Fortify [cost]" = "[Cost]: Attach this Fortification to target land you control. Activate
only as a sorcery." The activated ability's target check and its resolution are the loop's general
ones; only the target restriction is fortify's own:
* 702.67a target: a land on the battlefield controlled (layer 2) by the Fortification's controller
  (`legalF`; players are never legal: legalF_player; legalF_sound)
* 701.3a/c resolving: the loop's attach (GameAttach.attachG) moves the Fortification onto the land
  with a new timestamp (resolve_attaches); 701.3b protection / already attached: nothing
* 702.67b/301.6 (Fortification attached to a non-land) is a state-based matter, not this file
* sorcery timing is the activated ability's `sorc` flag (602.5d), as for equip (702.6a)
-/
namespace CR.FortifyLoop
open CR CR.Gm

/-! ## on the loop: target legality and the resolving attach (GameAttach.attachG) -/

/-- 702.67a / 608.2b: the loop's target check for fortify activated by Fortification f: a land on
the battlefield controlled (layer 2) by f's controller -/
def legalF (f : Nat) (g : Game) : Tgt → Bool
  | .obj t => match findBf g f, findBf g t with
    | some e, some l => l.p.hasType SB.CT.land && ctlLive g l == ctlLive g e
    | _, _ => false
  | .pl _ => false

theorem legalF_player (f q : Nat) (g : Game) : legalF f g (.pl q) = false := rfl

theorem legalF_sound (f t : Nat) (g : Game) (h : legalF f g (.obj t) = true) :
    ∃ e l, findBf g f = some e ∧ findBf g t = some l ∧ l.p.hasType SB.CT.land = true ∧ ctlLive g l = ctlLive g e := by
  simp only [legalF] at h
  split at h
  · rename_i e l he hl
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨e, l, he, hl, h.1, h.2⟩
  · cases h

/-- THEOREM (702.67a + 701.3a/c on the loop): resolving, a Fortification (not an Aura, not a
creature) attaches to the land: the loop's attach moves it with a new timestamp, unless the land
has protection from it or it is already there (701.3b) -/
theorem resolve_attaches (g : Game) (f t : Nat) (e l : GO) (he : findBf g f = some e) (hl : findBf g t = some l)
    (hne : e.p.id ≠ l.p.id) (ha : e.p.aura = false) (hc : e.p.creatureOrBattle = false)
    (hf : e.p.subs.contains subFortification = true)
    (hp : protFrom g l e.p = false) (hn : e.p.attached ≠ some t)
    (hk : ((!e.p.subs.contains subEquipment || l.p.isCreature) && (!e.p.subs.contains subFortification || l.p.ctype.testBit SB.CT.land)) = true) :
    attachG g f t = attachStamped g f (attachF g t) := by
  have h1 : attachLegal e l = true := by
    have ids : (e.p.id != l.p.id) = true := by simpa using hne
    simp only [attachLegal, ids, ha, hc, hf, Bool.false_eq_true, ite_false, Bool.or_true,
      Bool.true_and, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
    simpa only [hf, Bool.not_true, Bool.false_or] using hk
  have h2 : (e.p.attached != some t) = true := by simpa using hn
  simp [attachG, he, hl, h1, hp, h2]

end CR.FortifyLoop


namespace CR.EquipLoop
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- Equip uses the usual sorcery timing. -/
def equipAb (mana : Cost) : Ab := { mana := mana, sorc := true }

/-- The activating player's identity is retained for the target recheck,
even if someone else now controls the Equipment. -/
def equipTarget (player : Nat) (quality : Game → GO → Bool) (g : Game) : Tgt → Bool
  | .obj target =>
    (findBf g target).any fun o =>
      let now := UNow.uNow g.tbase g o o.p.id
      !(g.out.any (·.1 == target)) && now.ty.ctype.testBit SB.CT.creature &&
        now.ctrl == player && quality g o
  | .pl _ => false

def equipTargetOK (player source : Nat) (quality : Game → GO → Bool) (g : Game)
    (target : Nat) : Bool :=
  equipTarget player quality g (.obj target) &&
    (findBf g source).any (fun equipment => !(g.out.any (·.1 == source)) &&
      (findBf g target).any (fun host => !hasShroud g host && !protFrom g host equipment.p))

def equipEffect (player source : Nat) (quality : Game → GO → Bool) (target : Nat) : EffI :=
  .look (fun g => if equipTargetOK player source quality g target then 1 else 0) fun
    | 1 => .attach source target
    | _ => .prims 0 []

theorem equipEffect_illegal (g : Game) (player source : Nat) (quality : Game → GO → Bool) (target : Nat)
    (illegal : equipTargetOK player source quality g target = false) :
    (equipEffect player source quality target).run g = g := by
  simp [equipEffect, EffI.run, illegal, runPrims]

theorem equipEffect_legal (g : Game) (player source : Nat) (quality : Game → GO → Bool) (target : Nat)
    (legal : equipTargetOK player source quality g target = true) :
    (equipEffect player source quality target).run g = attachG g source target := by
  simp [equipEffect, EffI.run, legal]

/-- Every configured equip ability can be selected by its own activation
index. A successful activation uses the cost at that index. -/
theorem equipIndex_activates (abilities : GO → List Ab) (c : CS) (player source index : Nat)
    (equipment : GO) (cost : Cost) (pool : Mana)
    (priority : seatAllowed c.ps.s.g c.ps.holder player = true)
    (active : seatAllowed c.ps.s.g c.ps.active player = true)
    (empty : c.ps.s.stack.isEmpty = true)
    (found : findBf c.ps.s.g source = some equipment)
    (control : equipment.p.ctrl = player)
    (selected : (abilities equipment)[index]? = some (equipAb cost))
    (free : detained c.ps.s.g source = false)
    (paid : payS c player cost = some pool) :
    (activate abilities true c player source index []).ps.s.stack =
      (source, 2 * index + 1) :: c.ps.s.stack := by
  simp [activate, actBf, priority, found, control, selected, equipAb, active, empty,
    free, mayCast, actCost, loyOK, sacOOK, payCtrs, paid]

end CR.EquipLoop

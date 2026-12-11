import CR.GameMove
/-!
# W1 K13 (card faces): what a permanent printed with alternative characteristics is after it leaves the battlefield

The loop's battlefield mover `moveBf` (every destroy, sacrifice, exile, bounce of a permanent by an
effect) makes a new object (400.7) whose characteristics are `leaveP`: the card's NORMAL set
(GO.nrm, 709.4/712.6a/710.2/719.4) and never the set that was up on the battlefield; the card's
printed alternatives (GO.alt) and layout (GO.lay) stay with the card. One schema, quantified over
every game, permanent and destination zone; no card names.
-/
namespace CR.CovW1_K13
open CR CR.Gm

theorem findBf_id {g : Game} {t : Nat} {o : GO} (hf : findBf g t = some o) : o.p.id = t ∧ o.zone = .battlefield := by
  have := List.find?_some hf
  simp [onBf] at this
  exact this

/-- the object moveBf creates for permanent o -/
theorem moveBf_new (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    { o with zone := z, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o z, ts := g.fresh }).reborn }
      ∈ (moveBf g t z).objs := by
  simp [moveBf, hf]

/-- SCHEMA (712.6a, 710.2, 710.4, 719.4): a permanent printed with alternative sets of characteristics
(nrm = some n, not a copy) that leaves the battlefield is, in its new zone, a new object with only its
normal characteristics: name, card types, subtypes, colour, supertypes, keyword parameters and mana
value data are the normal set's, whatever face/half/prototype/flip state it had on the battlefield
(the "flipped"/"transformed" status is not remembered: the record is rebuilt from n). -/
theorem leave_normal (g : Game) (t : Nat) (z : Zone) (o : GO) (n : SB.Perm)
    (hf : findBf g t = some o) (hn : o.nrm = some n) (hc : o.cvo = none) :
    ∃ x ∈ (moveBf g t z).objs, x.p.id = g.fresh ∧ x.zone = z ∧ x.p.name = n.name ∧ x.p.ctype = n.ctype ∧
      x.p.subs = n.subs ∧ x.p.color = n.color ∧ x.p.sup = n.sup ∧ x.p.legend = n.legend ∧ x.p.tyP = n.tyP ∧
      x.p.kwp = n.kwp ∧ x.nrm = some n ∧ x.alt = o.alt ∧ x.lay = o.lay := by
  refine ⟨_, moveBf_new g t z o hf, ?_⟩
  simp [leaveP, nrmP, hn, hc, wear]

/-- 716.2a / 721.2a / 723.2a: "has an Adventure / an Omen / a prepare spell" is a property of the card's
printed alternatives (GO.alt, GO.lay), which every battlefield move keeps, whether or not that set is in
use: the new object has the same alternatives and layout -/
theorem leave_keeps_alts (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    ∃ x ∈ (moveBf g t z).objs, x.p.id = g.fresh ∧ x.alt = o.alt ∧ x.lay = o.lay ∧ x.nrm = o.nrm :=
  ⟨_, moveBf_new g t z o hf, by simp, rfl, rfl, rfl⟩

/-- the old object is gone (400.7): with fresh ids, nothing on the battlefield carries id t any more -/
theorem leave_old_gone (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) (hfresh : g.fresh ≠ t) :
    ∀ x ∈ (moveBf g t z).objs, x.p.id ≠ t :=
  Gm.move_old_gone g t z o hf hfresh

end CR.CovW1_K13

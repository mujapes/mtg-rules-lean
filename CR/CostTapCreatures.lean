import CR.GameActivate
/-!
# "Tap N untapped creatures you control" as an activation cost part (R32, item 3) — a LEAF

Built on the generic activation cost part (GameActivate.XCost, Ab.xc): the loop's activation
(actBf) checks `ok` before paying and applies the change after the other cost parts; every
activation invariant is already proved for all XCost. No existing module changes.

602.2b/601.2h (costs are paid in any order the player likes; all of them are paid), 107.5/302.6:
tapping an untapped creature you control as a cost is not the {T} symbol, so summoning sickness does
not stop it (302.6 only restricts {T}/{Q} abilities of the creature itself) — rule text 302.6.

* tapOK: the chosen creatures are distinct, other than the source (when `other`), on the
  battlefield, creatures, controlled by the payer, untapped, exactly n of them
* tapPay_tapped: after paying, every chosen creature is tapped
* tapPay_others: nothing else changes
* tapOK_untapped / tapOK_ctrl: a tapped creature or one another player controls can't be chosen
-/
namespace CR.CostTapCreatures
open CR CR.Gm

/-- the chosen creatures can pay "tap n untapped creatures you control" (`other`: "other than this") -/
def tapOK (n : Nat) (other : Bool) (g : Game) (pl src : Nat) (cs : List Nat) : Bool :=
  decide cs.Nodup && cs.length == n &&
    cs.all (fun i => (!other || i != src) && (findBf g i).any fun o => o.p.ctrl == pl && o.p.isCreature && !o.p.tapped)

/-- paying: tap each chosen permanent on the battlefield -/
def tapF (cs : List Nat) (o : GO) : GO :=
  if cs.contains o.p.id && onBf o then { o with p := { o.p with tapped := true } } else o

def tapCost (n : Nat) (other : Bool) : XCost where
  ok := tapOK n other
  h := fun _ _ _ cs => tapF cs
  hh := by intro _ _ _ cs o; unfold tapF; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- THEOREM: after paying, each chosen creature on the battlefield is tapped -/
theorem tapPay_tapped (n other) (a : Ab) (ha : a.xc = some (tapCost n other)) (pl src : Nat) (cs : List Nat) (g : Game)
    (o : GO) (ho : o ∈ g.objs) (hi : o.p.id ∈ cs) (hb : onBf o = true) :
    ∃ o' ∈ (xPay a pl src cs g).objs, o'.p.id = o.p.id ∧ o'.p.tapped = true := by
  refine ⟨tapF cs o, ?_, ?_, ?_⟩
  · simp only [xPay, ha]; exact List.mem_map_of_mem ho
  · unfold tapF; split <;> rfl
  · unfold tapF; rw [if_pos (by simp [hi, hb])]

/-- THEOREM: objects not chosen are untouched -/
theorem tapPay_others (n other) (a : Ab) (ha : a.xc = some (tapCost n other)) (pl src : Nat) (cs : List Nat) (g : Game)
    (o : GO) (hi : o.p.id ∉ cs) : tapF cs o = o ∧ (xPay a pl src cs g).objs = g.objs.map (tapF cs) := by
  refine ⟨?_, by simp [xPay, ha, tapCost]⟩
  unfold tapF; rw [if_neg (by simp [hi])]

/-- THEOREM (602.2b): an already tapped creature can't be tapped to pay -/
theorem tapOK_untapped (n other) (g : Game) (pl src : Nat) (cs : List Nat) (i : Nat) (hi : i ∈ cs) (o : GO)
    (hf : findBf g i = some o) (ht : o.p.tapped = true) : tapOK n other g pl src cs = false := by
  unfold tapOK
  have : (cs.all fun i => (!other || i != src) && (findBf g i).any fun o => o.p.ctrl == pl && o.p.isCreature && !o.p.tapped) = false :=
    List.all_eq_false.mpr ⟨i, hi, by simp [hf, ht]⟩
  simp [this]

/-- THEOREM ("you control"): a creature another player controls can't be tapped to pay -/
theorem tapOK_ctrl (n other) (g : Game) (pl src : Nat) (cs : List Nat) (i : Nat) (hi : i ∈ cs) (o : GO)
    (hf : findBf g i = some o) (hc : o.p.ctrl ≠ pl) : tapOK n other g pl src cs = false := by
  unfold tapOK
  have : (cs.all fun i => (!other || i != src) && (findBf g i).any fun o => o.p.ctrl == pl && o.p.isCreature && !o.p.tapped) = false :=
    List.all_eq_false.mpr ⟨i, hi, by simp [hf, hc]⟩
  simp [this]

/-- THEOREM ("other"): the source can't tap itself for an "other" cost -/
theorem tapOK_other (n : Nat) (g : Game) (pl src : Nat) (cs : List Nat) (hi : src ∈ cs) : tapOK n true g pl src cs = false := by
  unfold tapOK
  have : (cs.all fun i => (!true || i != src) && (findBf g i).any fun o => o.p.ctrl == pl && o.p.isCreature && !o.p.tapped) = false :=
    List.all_eq_false.mpr ⟨src, hi, by simp⟩
  rw [this]; simp

/-- THEOREM: exactly n creatures -/
theorem tapOK_count (n other) (g : Game) (pl src : Nat) (cs : List Nat) (h : tapOK n other g pl src cs = true) : cs.length = n := by
  unfold tapOK at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

end CR.CostTapCreatures

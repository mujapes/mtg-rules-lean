import CR.KwSaddled
/-!
# 702.169 Solved and 702.186 ∞ (harnessed): designation-gated abilities on the loop (R31)

The loop reads an object's abilities from per-object functions: triggered abilities `abil : GO →
List GPat` (Rules.abil, GameTrig.collect) and activated abilities `GO → List Ab` (GameActivate.activate
indexes `(abil o)[k]?`). An ability that exists only while the object has a designation is ONE
general construction, `gated d base extra o = base o ++ (extra o if o is designated d)`:
* 702.169b/c/d "Solved — [ability]": static / triggered / activated only while the Case is solved
  (d = solved, SB.Desig.solved, kept by cleanup, KwSaddled.solved_cleanup)
* 702.186a/b "∞ — [ability]": only while the permanent is harnessed (d = harnessed, 701.64)
Theorems:
* gated_off / gated_on: the ability list without / with the designation
* act_gated_off: 702.169d an activated gated ability can't be activated while not designated (the
  loop's activate leaves the game unchanged)
* trig_gated_off: 702.169c a gated triggered ability is not among the object's abilities while not
  designated, so collect never sees it
* gated_mono: the printed abilities are there either way (702.169a: the keyword adds, never removes)
-/
namespace CR.KwSolved
open CR CR.Gm CR.GameValid CR.KwSaddled

/-- abilities present only while designated d (702.169b-d, 702.186b) -/
def gated {α} (d : SB.Desig) (base extra : GO → List α) : GO → List α :=
  fun o => base o ++ (if hasD d o.p then extra o else [])

theorem gated_off {α} (d : SB.Desig) (base extra : GO → List α) (o : GO) (h : hasD d o.p = false) :
    gated d base extra o = base o := by simp [gated, h]

theorem gated_on {α} (d : SB.Desig) (base extra : GO → List α) (o : GO) (h : hasD d o.p = true) :
    gated d base extra o = base o ++ extra o := by simp [gated, h]

theorem gated_mono {α} (d : SB.Desig) (base extra : GO → List α) (o : GO) (x : α) (hx : x ∈ base o) :
    x ∈ gated d base extra o := by
  unfold gated; exact List.mem_append_left _ hx

/-- THEOREM (702.169d "Activate only if this Case is solved", 702.186b): a gated activated ability
(index past the printed ones) of a battlefield object that is not designated can't be activated:
the loop's activation changes nothing -/
theorem act_gated_off (d : SB.Desig) (base extra : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat)
    (cs : List Nat) (o : GO) (hf : findBf c.ps.s.g src = some o) (hd : hasD d o.p = false)
    (hk : (base o).length ≤ k) : activate (gated d base extra) m c pl src k cs = c := by
  unfold activate; simp only [hf]; split
  · rfl
  · unfold actBf; split
    · rfl
    · simp only [gated_off d base extra o hd, List.getElem?_eq_none hk]

/-- THEOREM (702.169c "This ability triggers only if this Case is solved"): while not solved, no
gated triggered ability is among the object's abilities -/
theorem trig_gated_off (d : SB.Desig) (base extra : GO → List GPat) (o : GO) (p : GPat)
    (hd : hasD d o.p = false) (hp : p ∈ gated d base extra o) : p ∈ base o := by
  rwa [gated_off d base extra o hd] at hp

/-- 702.169b/702.186b: while designated the extra ability is there -/
theorem gated_present {α} (d : SB.Desig) (base extra : GO → List α) (o : GO) (x : α)
    (hd : hasD d o.p = true) (hx : x ∈ extra o) : x ∈ gated d base extra o := by
  rw [gated_on d base extra o hd]; exact List.mem_append_right _ hx

/-- 702.169a: Solved abilities read the Case's solved designation; 702.186a: ∞ the harnessed one -/
def solvedAb {α} (base extra : GO → List α) : GO → List α := gated .solved base extra
def infAb {α} (base extra : GO → List α) : GO → List α := gated .harnessed base extra

private def solvedPermanent (o : GO) : Bool :=
  onBf o && o.p.des.contains .solved

/-- Install the solved condition for card data in the normal trigger and
activation paths. Keep printed trigger slots stable for targeting and
resolution, irrespective of the current designation. -/
def withSolvedAbilities (R : Rules) (triggered activated : Nat → Nat → Bool) : Rules :=
  { R with
    abil := fun o => (R.abil o).zipIdx.map fun (pat, index) =>
      if triggered o.p.name index && !solvedPermanent o then fun _ _ => false else pat
    actWhen := fun o index pos g =>
      R.actWhen o index pos g && (!activated (l1 g o.p).name index || solvedPermanent o) }

theorem solvedActivation_blocked (R : Rules) (triggered activated : Nat → Nat → Bool)
    (o : GO) (index : Nat) (pos : TurnPos) (g : Game)
    (marked : activated (l1 g o.p).name index = true)
    (unsolved : o.p.des.contains .solved = false) :
    (withSolvedAbilities R triggered activated).actWhen o index pos g = false := by
  simp only [withSolvedAbilities, solvedPermanent, marked, unsolved, Bool.and_false, Bool.not_true, Bool.false_or]

theorem solvedTrigger_keeps_slots (R : Rules) (triggered activated : Nat → Nat → Bool) (o : GO) :
    ((withSolvedAbilities R triggered activated).abil o).length = (R.abil o).length := by
  simp [withSolvedAbilities]

end CR.KwSolved

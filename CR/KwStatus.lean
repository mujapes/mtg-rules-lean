import CR.ExtStore
/-!
# Keyword statuses and special actions (R33 breadth)

* statuses that end for good: 702.103f/702.103g bestowed (ends when the Aura becomes unattached or phases
  in unattached), 702.62b suspended (in exile, with suspend, with a time counter), 702.140b mutating
  (ceases when its target is illegal as it begins resolving), 702.95c/702.95d soulbond pairing (only
  one partner; not paired if either is no longer a creature), 702.122d "can't crew".
* special actions do not use the stack (116): 702.143b foretell, 702.170b plot, 702.139c companion,
  702.106c turning a hidden agenda face up; on the loop a special action is Rules.sa (SAct): it changes
  objects in place (Kept) and the extension store only, so it adds nothing to the stack and moves no object.
-/
namespace CR.KwStatus
open CR CR.Gm CR.GameValid

/-- 702.103f/g: bestowed stays only while attached -/
def bestowedAfter (bestowed attached : Bool) : Bool := bestowed && attached

theorem bestow_ends (b : Bool) : bestowedAfter b false = false := by simp [bestowedAfter]
theorem bestow_never_back (a : Bool) : bestowedAfter (bestowedAfter true false) a = false := by simp [bestowedAfter]

/-- 702.62b: suspended -/
def suspended (inExile hasSuspend : Bool) (time : Nat) : Bool := inExile && hasSuspend && decide (0 < time)

theorem suspended_needs_time (e s : Bool) : suspended e s 0 = false := by simp [suspended]

/-- 702.140b: a mutating spell with an illegal target is an ordinary creature spell -/
def mutating (wasMutating targetLegal : Bool) : Bool := wasMutating && targetLegal

theorem mutate_illegal (m : Bool) : mutating m false = false := by simp [mutating]

/-- 702.95d: pairing as a partner table; pairing a with b removes their old pairs -/
def pair (ps : List (Nat × Nat)) (a b : Nat) : List (Nat × Nat) :=
  (a, b) :: ps.filter (fun p => p.1 != a && p.2 != a && p.1 != b && p.2 != b)

theorem pair_unique (ps : List (Nat × Nat)) (a b c : Nat) (h : (a, c) ∈ pair ps a b) : c = b := by
  simp only [pair, List.mem_cons, List.mem_filter, Prod.mk.injEq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact (h.1.1.1 trivial).elim

/-- 702.95c: pairing happens only if both are still creatures -/
def pairIf (ps : List (Nat × Nat)) (a b : Nat) (creA creB : Bool) : List (Nat × Nat) :=
  if creA && creB then pair ps a b else ps

theorem pair_not_creature (ps a b) (cb : Bool) : pairIf ps a b false cb = ps := by simp [pairIf]

/-- 702.122d: a creature that "can't crew" is never among the creatures tapped to crew -/
def crewOK (cant : Nat → Bool) (cs : List Nat) : Bool := cs.all (fun i => !cant i)

theorem cant_crew (cant : Nat → Bool) (cs : List Nat) (i : Nat) (h : crewOK cant cs = true) (hi : i ∈ cs) :
    cant i = false := by
  simp only [crewOK, List.all_eq_true, Bool.not_eq_true'] at h; exact h i hi

/-- THEOREM (116, 702.143b/170b/139c/106c): a special action moves no object and changes no object's identity -/
theorem sa_no_move (a : SAct) (pl : Nat) (g : Game) :
    (a.run pl g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧ (a.run pl g).fresh = g.fresh + a.stamps pl g := by
  refine ⟨?_, rfl⟩
  simp only [SAct.run, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (a.hh pl g o).1, (a.hh pl g o).2.1]

theorem sa_no_event (a : SAct) (pl : Nat) (g : Game) (he : a.ev pl g = []) : (a.run pl g).evs = g.evs := by
  simp [SAct.run, he]

end CR.KwStatus

import CR.GameValidP3
/-!
# 400.12: an action on a zone is performed on all cards in that zone (R23)

The loop's zone-wide library action `EffI.bottom pl q` (401.4: pl's library cards with q go to the
bottom in the random order Game.rnd). With q = "every card" it is the whole-zone instruction
("put your library ... in a random order", 400.12):
* every card of the zone takes part (all_cards)
* the zone itself is not affected: the same objects, each in the same zone with the same id
  (same_objs, same_zones); no card leaves or enters the zone, no event
-/
namespace CR.ZoneAll
open CR CR.Gm CR.GameValid

/-- 400.12: the whole-library instruction -/
def wholeLib (pl : Nat) : GameValid.EffI := .bottom pl (fun _ => true)

theorem run_eq (g : Game) (pl : Nat) (hidden : NoPublicLibrary g) :
    (wholeLib pl).run g = { g with objs := botObjs g pl (fun _ => true) } := bottom_private g pl _ hidden

/-- 400.12: every card in pl's library is one of the cards the action is performed on -/
theorem all_cards (g : Game) (pl : Nat) (o : GO) (ho : o ∈ g.objs) (hz : isZ .library pl o = true) :
    o ∈ (g.objs.filter (fun o => isZ .library pl o && true)).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id)) := by
  rw [(List.mergeSort_perm _ _).mem_iff]; simp [ho, hz]

/-- 400.12: the zone itself is not affected: the same objects (a permutation) -/
theorem same_objs (g : Game) (pl : Nat) (hidden : NoPublicLibrary g) :
    ((wholeLib pl).run g).objs.Perm g.objs := by
  rw [run_eq g pl hidden]
  exact botObjs_perm g pl _

/-- each object keeps its id and zone (nothing changes zones, 400.7 does not apply) -/
theorem same_zones (g : Game) (pl : Nat) (o : GO) (hidden : NoPublicLibrary g) :
    o ∈ ((wholeLib pl).run g).objs ↔ o ∈ g.objs :=
  (same_objs g pl hidden).mem_iff

/-- no event: nothing triggers on a zone-wide reorder (no card moved between zones) -/
theorem no_event (g : Game) (pl : Nat) : ((wholeLib pl).run g).evs = g.evs := rfl

/-- the library is the same size afterwards -/
theorem lib_count (g : Game) (pl : Nat) :
    (((wholeLib pl).run g).objs.filter (isZ .library pl)).length = (g.objs.filter (isZ .library pl)).length := by
  let selected := fun o => isZ .library pl o && true
  let ordered := botObjs g pl (fun _ => true)
  change (((renewLibraryIds g selected g.fresh ordered).1).filter (isZ .library pl)).length = _
  have views := renewLibraryIds_map g selected (isZ .library pl) (fun _ _ => rfl) g.fresh ordered
  have count := congrArg (fun l : List Bool => (l.filter id).length) views
  simp only [List.filter_map, List.length_map, Function.comp_apply, id_eq] at count
  exact count.trans (((botObjs_perm g pl _).filter _).length_eq)

end CR.ZoneAll

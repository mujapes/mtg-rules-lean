import CR.GameLayers
/-!
# W0 K07: characteristics on the machine's layer reads (colNow layer 5, refresh layer 7)
-/
namespace CR.CovW0_K07
open CR CR.Gm

/-- THEOREM (105.3): a colour effect that sets a colour, newest in timestamp order, replaces all
previous colours; one that adds a colour ("in addition") keeps them -/
theorem colour_replaces (g : Game) (s : SB.Perm) (c : Nat) (e : Bool) (hs : lsAll g 5 .color = []) :
    colNow { g with ceffs := g.ceffs ++ [(s.id, true, c, e)] } s = c ∧
    colNow { g with ceffs := g.ceffs ++ [(s.id, false, c, e)] } s = colNow g s ||| c := by
  constructor
  · rw [colNow_old { g with ceffs := g.ceffs ++ [(s.id, true, c, e)] } s hs]; simp [colOld, List.foldl_append, l1_ceffs, l1_id]
  · rw [colNow_old { g with ceffs := g.ceffs ++ [(s.id, false, c, e)] } s hs, colNow_old g s hs]; simp [colOld, List.foldl_append, l1_ceffs, l1_id]

/-- THEOREM (113.6a): characteristic-defining P/T apply in every zone: after the layer refresh every
object, wherever it is, has the P/T its base and effects define (plus counters) -/
theorem cda_every_zone (base effs) (g : Game) (o : GO) (ho : o ∈ (refresh base effs g).objs) :
    ∃ x ∈ g.objs, o.zone = x.zone ∧ o.p.id = x.p.id ∧
      o.p.tough = (ptOf base effs x.p.id).2 + ((x.p.plus : Int) - x.p.minus) := by
  unfold refresh at ho; simp only [List.mem_map] at ho
  obtain ⟨x, hx, rfl⟩ := ho
  exact ⟨x, hx, rfl, rfl, rfl⟩

/-- THEOREM (122.1a): a plus-one counter adds 1 to power and toughness (layer 7c), a minus-one counter
subtracts 1, on whatever the other effects give -/
theorem counter_pt (base effs) (g : Game) (x : GO) :
    let r := fun (y : GO) => ((refresh base effs { g with objs := [y] }).objs.head?.map fun o => (o.p.power, o.p.tough))
    r { x with p := { x.p with plus := x.p.plus + 1 } } =
      some (((ptOf base effs x.p.id).1 + ((x.p.plus : Int) - x.p.minus) + 1).toNat, (ptOf base effs x.p.id).2 + ((x.p.plus : Int) - x.p.minus) + 1) ∧
    r { x with p := { x.p with minus := x.p.minus + 1 } } =
      some (((ptOf base effs x.p.id).1 + ((x.p.plus : Int) - x.p.minus) - 1).toNat, (ptOf base effs x.p.id).2 + ((x.p.plus : Int) - x.p.minus) - 1) := by
  simp only [refresh, List.map_cons, List.map_nil, List.head?_cons, Option.map_some]
  constructor <;> (congr 2 <;> push_cast <;> omega)

/-- THEOREM (110.5c): a status is kept until something changes it: recomputing characteristics
leaves every object's tapped status (and counters, damage) as it was -/
theorem status_kept (base effs) (g : Game) :
    (refresh base effs g).objs.map (fun o => (o.p.tapped, o.p.plus, o.p.minus, o.p.damage)) =
      g.objs.map (fun o => (o.p.tapped, o.p.plus, o.p.minus, o.p.damage)) := by
  unfold refresh; simp only [List.map_map]; rfl
end CR.CovW0_K07

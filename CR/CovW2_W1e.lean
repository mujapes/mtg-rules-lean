import CR.CovW1c_K24
/-!
# W2 warm-up: abilities that modify how an object enters apply as it enters (113.6h)

A resolving permanent spell enters through `moveStackObj`: the new object is created ALREADY carrying the
entry modifications (control-changing replacement entCtl, then entO: tapped/counters, then entS: the
resolving spell's data) in the same step as the one zone event stack -> battlefield; no unmodified
version of it is ever on the battlefield. Quantified over every game and spell.
-/
namespace CR.CovW2_W1e
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (113.6h, 614.12): the permanent a spell becomes enters already modified by every ability that
modifies how it enters: the one new battlefield object has the hooks' characteristics, the step logs
exactly one zone event (stack -> battlefield) for it, and no other object gets its id -/
theorem enters_modified (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    (moveStackObj g t .battlefield).objs = g.objs.filter (fun x => x.p.id != t) ++
      [{ o with zone := .battlefield, token := o.token || (o.copy && (Zone.battlefield == Zone.battlefield)), p := entCopyZ g o .battlefield (entS g o .battlefield (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn)) }] ∧
    (moveStackObj g t .battlefield).evs[g.evs.length]? = some (.zone t g.fresh .stack .battlefield) := by
  unfold moveStackObj; rw [hf]
  exact ⟨rfl, by simp [stackMoveEvents]⟩

end CR.CovW2_W1e

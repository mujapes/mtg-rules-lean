import CR.LayerType
/-!
# CR 702.161a living metal (R42, GAPS 338 (3))
"As long as it's your turn, this permanent is an artifact creature" (a 613.1d layer-4 effect,
"is also": no types removed). Model: Game.teffAP holds (seat, type-changing effect) entries that
are in force only while seat = Game.apl (the active player). `tyGL` is layer 4 with them.
R43: the loop tyG (LayerType) now includes apTE, and advStepX (withXqT) sets apl := active seat.
-/
namespace CR.Gm
open CR.SB

/-- layer 4 with the turn-conditioned effects after the stored ones -/
def tyGL (base : Nat → TyV) : Game → GO → TyV := fun g o => tyD base ((impE base g (keyT g o) ++ apTE g ++ g.teffs).map teOf) g (keyT g o)

/-- 702.161a: the living metal effect of permanent id: "is also a creature", lasting (not until end of turn) -/
def lmTE (id : Nat) : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool) := (id, false, 0, true, [], false, fun _ => false)

/-- 702.161a: the static ability of a permanent controlled by seat -/
def addLM (seat id : Nat) (g : Game) : Game := { g with teffAP := g.teffAP ++ [(seat, lmTE id)] }

/-- no conditional effect of the active player: layer 4 is the old one -/
theorem tyGL_off (base) (g : Game) (o : GO) (h : ∀ e ∈ g.teffAP, e.1 ≠ g.apl) (hR : rowsT g = []) : tyGL base g o = tyG base g o := by
  rw [tyG_old base g o hR]
  have : apTE g = [] := by
    simp only [apTE, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]; exact h
  simp [tyGL, tyOld, this]

/-- THEOREM 702.161a: during its controller's turn a living metal permanent is a creature, whatever
the other conditional effects (its entry comes last among them), with no later stored type effect
(those have later timestamps, 613.7, and apply after it) -/
theorem lm_creature (base) (g : Game) (o : GO) (ht : g.teffs = []) :
    (tyGL base (addLM g.apl o.p.id g) o).cre = true := by
  have e : apTE (addLM g.apl o.p.id g) = apTE g ++ [lmTE o.p.id] := by
    simp only [apTE, addLM, List.filter_append, List.map_append]; simp; try rfl
  have e2 : (addLM g.apl o.p.id g).teffs = [] := ht
  simp only [tyGL, e, e2, tyD, ← List.append_assoc, List.map_append, List.foldl_append]
  simp [teOf, applyT, lmTE, keyT_id]

/-- THEOREM 702.161a: on another player's turn the ability does nothing -/
theorem lm_offturn (base) (g : Game) (o : GO) (seat : Nat) (hs : seat ≠ g.apl) :
    tyGL base (addLM seat o.p.id g) o = tyGL base g o := by
  have e : apTE (addLM seat o.p.id g) = apTE g := by simp [apTE, addLM, List.filter_append, hs]; try rfl
  have ei : ∀ x, impE base (addLM seat o.p.id g) x = impE base g x := fun _ => rfl
  simp only [tyGL, e, ei]; rfl

end CR.Gm

namespace CR.Gm
open CR.SB
/-- R43: tyGL is the loop's layer 4 whenever the store holds no layer-4 rows (LayerType.tyG_old) -/
theorem tyGL_eq (base) (g : Game) (o : GO) (hR : rowsT g = []) : tyGL base g o = tyG base g o := (tyG_old base g o hR).symm

/-- THEOREM 702.161a on the loop: in the loop's own layer 4 (tyG), a living metal permanent of the active
player is a creature -/
theorem lm_creature_loop (base) (g : Game) (o : GO) (ht : g.teffs = []) (hR : rowsT g = []) : (tyG base (addLM g.apl o.p.id g) o).cre = true := by
  rw [← tyGL_eq base (addLM g.apl o.p.id g) o hR]; exact
    lm_creature base g o ht
end CR.Gm

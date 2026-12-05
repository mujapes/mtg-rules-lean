import CR.GameLayers
import CR.Replace
/-!
# Replacement effects on the combined game (614-616 joined to effect primitives)

Every effect instruction is a proposed event; before it happens it goes through the
replacement machinery (Replace.lean: 616.1 loop, 614.5 each effect once, tiers 616.1a-e).
The event that comes out (or nothing, 614.10/615 prevention) is what actually happens.
-/
namespace CR.Gm
open CR

def primR (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) : Game :=
  match (replace pick rs q).1 with
  | none => g
  | some q' => prim src g q'

def runPrimsR (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (src : Nat) (g : Game) (ps : List Prim) : Game :=
  ps.foldl (primR pick rs src) g

/-! ## Theorems (all states, all replacement effects) -/

/-- 614.1: with no applicable replacement effect, the instruction happens unchanged. -/
theorem primR_none (pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim)
    (h : ∀ r ∈ rs, r.applies q = false) : primR pick rs src g q = prim src g q := by
  unfold primR; rw [replace_none_apply pick rs q h]

/-- with no replacement effects at all, effects run exactly as GameEff says. -/
theorem runPrimsR_nil (pick : List (Rep Prim) → Prim → Nat) (src : Nat) (ps : List Prim) : ∀ g, runPrimsR pick [] src g ps = runPrims src g ps := by
  induction ps with
  | nil => intro g; rfl
  | cons q qs ih =>
    intro g; simp only [runPrimsR, runPrims, List.foldl_cons]
    rw [primR_none pick [] src g q (by simp)]; exact ih _

/-- 614.10/615: an event replaced by nothing does not happen — the game is unchanged. -/
theorem prevented (pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim)
    (h : (replace pick rs q).1 = none) : primR pick rs src g q = g := by
  unfold primR; rw [h]

/-- replaced or not, an instruction never moves or creates objects. -/
theorem primR_keeps_ids (pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) :
    (primR pick rs src g q).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold primR; split
  · rfl
  · exact (prim_keeps_ids src g _).1

end CR.Gm

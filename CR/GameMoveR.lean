import CR.GameMove
import CR.Replace
/-!
# Zone moves through the replacement loop (614.1, 614.6, 616; 701.8/701.21/701.13)

A move of a permanent is a proposed event `Mv` (object, destination). Before it happens it
passes the generic replacement machinery (Replace.lean): "exile it instead" (614.1a/614.6),
"return it to hand instead", or nothing (the move does not happen). Termination, each
effect once (614.5) and settledness (replace_settled) come from Replace.lean for free.
-/
namespace CR.Gm
open CR

structure Mv where
  t  : Nat
  to : Zone
deriving DecidableEq, Repr

def moveR (pick : List (Rep Mv) → Mv → Nat) (rs : List (Rep Mv)) (g : Game) (m : Mv) : Game :=
  match (replace pick rs m).1 with
  | none => g
  | some m' => moveBf g m'.t m'.to

/-- 701.8a + 702.12b destroy, now with replacement: indestructible still stops it first. -/
def destroyR (pick : List (Rep Mv) → Mv → Nat) (rs : List (Rep Mv)) (g : Game) (t : Nat) : Game :=
  match findBf g t with
  | some o => if o.p.has SB.Flag.indestr then g
              else if regenerationShieldApplies g o || o.p.ctrs.contains SB.CK.shield then repOff g t   -- W1: 701.19a regeneration or 122.1c shield (GameMove.dRep)
              else moveR pick rs g ⟨t, finZ o⟩
  | none => g

def sacrificeR (pick : List (Rep Mv) → Mv → Nat) (rs : List (Rep Mv)) (g : Game) (pl t : Nat) : Game :=
  match findBf g t with
  | some o => if o.p.ctrl == pl then moveR pick rs g ⟨t, finZ o⟩ else g
  | none => g

/-! ## Theorems (all states, all replacement effects) -/

/-- 614.1: no applicable replacement: the move happens unchanged. -/
theorem moveR_plain (pick) (rs : List (Rep Mv)) (g : Game) (m : Mv) (h : ∀ r ∈ rs, r.applies m = false) :
    moveR pick rs g m = moveBf g m.t m.to := by
  unfold moveR; rw [replace_none_apply pick rs m h]

/-- with no replacement effects at all, destroy is exactly GameMove.destroy. -/
theorem destroyR_nil (pick) (g : Game) (t : Nat) : destroyR pick [] g t = destroy g t := by
  unfold destroyR destroy
  cases hf : findBf g t with
  | none => rfl
  | some o =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact moveR_plain pick [] g _ (by simp)

/-- 614.6: a move replaced by nothing does not happen. -/
theorem moveR_prevented (pick) (rs : List (Rep Mv)) (g : Game) (m : Mv) (h : (replace pick rs m).1 = none) :
    moveR pick rs g m = g := by
  unfold moveR; rw [h]

/-- 614.1a "instead": whatever the loop settles on is the move that really happens. -/
theorem moveR_result (pick) (rs : List (Rep Mv)) (g : Game) (m m' : Mv) (h : (replace pick rs m).1 = some m') :
    moveR pick rs g m = moveBf g m'.t m'.to := by
  unfold moveR; rw [h]

/-- replacement cannot get around indestructible: destroying it still does nothing. -/
theorem destroyR_indestr (pick rs) (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = true) : destroyR pick rs g t = g := by
  simp only [SB.Perm.has] at hi; simp [destroyR, hf, hi]

end CR.Gm

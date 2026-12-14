import CR.GameValid
import CR.GameReplace
import CR.LibFrame
set_option linter.deprecated false
/-!
# Proof library: frames of the board operations (R7, kernel/notes/proof-patterns.md)

The board operations (one SBA step, primitives and their replacement-aware form, moves between
zones, tapping, attaching, putting onto) change objects and events but none of the lists outside
the board: `Lib.GKeeps g (f g)` (outside, ctleffs, fcast). Proved once here; OutsideGame's `_out`,
CtlRun's `_ctl` and FcastRun's `_fc` facts are its projections. `foldl_gkeeps`: a fold of keeping
steps keeps. General: all games, all arguments.
-/
namespace CR.Lib
open CR CR.Gm

theorem foldl_gkeeps {α : Type} (f : Game → α → Game) (hf : ∀ g a, GKeeps g (f g a)) :
    ∀ (l : List α) (g : Game), GKeeps g (l.foldl f g)
  | [], g => GKeeps.refl g
  | a :: l, g => (hf g a).trans (foldl_gkeeps f hf l (f g a))

theorem ite_gkeeps (p : Prop) [Decidable p] {g g' : Game} (h : GKeeps g g') : GKeeps g (if p then g' else g) := by
  split; exact h; exact GKeeps.refl g

theorem step_gkeeps (g : Game) : GKeeps g (Gm.step g) := by
  unfold Gm.step; split <;> exact ⟨rfl, rfl, rfl⟩

theorem prim_gkeeps (src : Nat) (g : Game) (p : Prim) : GKeeps g (prim src g p) := by
  cases p <;> simp only [prim] <;> (try split) <;> refine ⟨?_, ?_, ?_⟩ <;> first | rfl | simp

theorem runPrims_gkeeps (src : Nat) (ps : List Prim) (g : Game) : GKeeps g (runPrims src g ps) :=
  foldl_gkeeps _ (prim_gkeeps src) ps g

theorem primR_gkeeps (pick rs src) (g : Game) (q : Prim) : GKeeps g (primR pick rs src g q) := by
  unfold primR; split
  · exact GKeeps.refl _
  · exact prim_gkeeps _ _ _

theorem moveBf_gkeeps (g : Game) (t : Nat) (z : Zone) : GKeeps g (moveBf g t z) := by
  unfold moveBf; split <;> exact ⟨rfl, rfl, rfl⟩

theorem xPay_gkeeps (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) : GKeeps g (xPay a pl src cs g) := by
  obtain ⟨f, e, _⟩ := xPay_shape a pl src cs g; rw [e]; exact ⟨rfl, rfl, rfl⟩

theorem crewRec_gkeeps (g : Game) (src : Nat) (a : Ab) (cs : List Nat) : GKeeps g (crewRec g src a cs) := by
  exact ⟨rfl, rfl, rfl⟩

theorem exhMark_gkeeps (g : Game) (pl src k : Nat) (b : Bool) : GKeeps g (exhMark g pl src k b) := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩

theorem sacAll_gkeeps (g : Game) (l : List Nat) : GKeeps g (sacAll g l) :=
  ⟨sacAll_outside l g, sacAll_ctleffs l g, sacAll_fcast l g⟩

theorem sacSelf_gkeeps (g : Game) (src : Nat) (b : Bool) : GKeeps g (sacSelf g src b) :=
  ⟨sacSelf_outside g src b, sacSelf_ctleffs g src b, sacSelf_fcast g src b⟩

theorem moveFirst_gkeeps (q : GO → Bool) (z : Zone) (g : Game) : GKeeps g (moveFirst q z g) := by
  unfold moveFirst; split <;> exact ⟨rfl, rfl, rfl⟩

theorem setTap_gkeeps (g : Game) (t : Nat) (on : Bool) : GKeeps g (setTap g t on) := by
  unfold setTap; split
  · exact GKeeps.refl _
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem tapAll_gkeeps : ∀ (g : Game) (l : List Nat), GKeeps g (tapAll g l)
  | g, [] => GKeeps.refl g
  | g, i :: is => (setTap_gkeeps g i true).trans (tapAll_gkeeps _ is)

theorem loyG_gkeeps (g : Game) (src : Nat) (l : Option Int) : GKeeps g (loyG g src l) := by
  cases l with
  | none => exact GKeeps.refl _
  | some n => simp only [loyG]; split <;> exact ⟨rfl, rfl, rfl⟩

theorem attachG_gkeeps (g : Game) (a t : Nat) : GKeeps g (attachG g a t) := by
  rcases attachG_cases g a t with e | e <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩

theorem attachPG_gkeeps (g : Game) (a q : Nat) : GKeeps g (attachPG g a q) := by
  rcases attachPG_cases g a q with e | e <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩

theorem mvBf_gkeeps (g : Game) (t : Nat) : GKeeps g (mvBf g t) := by
  have h := moveFirst_gkeeps (fun o => o.zone != .stack && o.p.id == t) .battlefield g
  rcases mvBf_cases g t with e | e <;> rw [e]
  · exact h
  · exact ⟨h.outside, h.ctleffs, h.fcast⟩

theorem putOnto_gkeeps (g : Game) (t h : Nat) : GKeeps g (putOnto g t h) := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  all_goals first | exact GKeeps.refl _ | exact mvBf_gkeeps _ _ | exact (mvBf_gkeeps _ _).trans (attachG_gkeeps _ _ _)

end CR.Lib

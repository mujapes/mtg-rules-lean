import CR.GameValidP3
/-!
# W0 K06: effects touch permanents only (onObj reads the battlefield)
-/
namespace CR.CovW0_K06
open CR CR.Gm CR.GameValid

theorem onObj_off (g : Game) (t : Nat) (f : GO → GO) (o : GO) (ho : o ∈ g.objs) (hz : o.zone ≠ .battlefield) :
    o ∈ (onObj g t f).objs := by
  simp only [onObj, List.mem_map]
  exact ⟨o, ho, by simp [hz]⟩

/-- THEOREM (609.2): an effect's object instruction (damage, counters, healing, loyalty) applies
only to permanents: every object outside the battlefield is still there, unchanged -/
theorem prim_off_bf (src : Nat) (g : Game) (p : Prim) (o : GO) (ho : o ∈ g.objs) (hz : o.zone ≠ .battlefield) :
    o ∈ (prim src g p).objs := by
  cases p <;> simp only [prim] <;> (try split) <;> (try exact ho) <;>
    first
    | exact onObj_off g _ _ o ho hz
    | (simp only [cdmRec, setLife]; exact ho)
    | (simp only [setLife]; exact ho)
    | exact ho
/-- 403.2: an instruction composed entirely of ordinary primitives
preserves every object outside the battlefield. -/
theorem prims_off_bf (src : Nat) (g : Game) (ps : List Prim) (o : GO)
    (present : o ∈ g.objs) (outside : o.zone ≠ .battlefield) :
    o ∈ ((EffI.prims src ps).run g).objs := by
  change o ∈ (runPrims src g ps).objs
  induction ps generalizing g with
  | nil => exact present
  | cons p rest ih =>
    exact ih (prim src g p) (prim_off_bf src g p o present outside)

end CR.CovW0_K06

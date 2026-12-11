import CR.CovW1_K09
/-!
# W3 warm-up: "prevent the next N damage that would be dealt to each of [creatures]" (615.11)

On the machine a prevention shield is an extension-store record [t, N, k] (CovW1_K09, tag 40) read by
the damage path as the replacement shRep t N k and depleted by the write-back (Game.repW = shW, by its
tag k). The effect for several untargeted creatures writes ONE record per creature (its own tag), so
each creature has its own shield: a shield applies only to damage to its creature, and using it
depletes only its own record.
-/
namespace CR.CovW3_W1e
open CR CR.Gm CR.GameValid CR.CovW1_K09

/-- 615.11: one shield per creature (tags k0, k0+1, ...) -/
def eachB (ts : List Nat) (N k0 : Nat) (g : Game) : Game :=
  { g with ext := fun x => if x = shTag then g.ext x ++ (ts.zipIdx.map fun (t, i) => [(t : Int), (N : Int), ((k0 + i : Nat) : Int)]) else g.ext x }

def eachE (ts : List Nat) (N k0 : Nat) : EffI := .book (eachB ts N k0) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- THEOREM (615.11): resolving the effect creates a shield record for each of the creatures, with the
full N each -/
theorem each_shield (ts : List Nat) (N k0 : Nat) (g : Game) :
    ((eachE ts N k0).run g).ext shTag = g.ext shTag ++ (ts.zipIdx.map fun (t, i) => [(t : Int), (N : Int), ((k0 + i : Nat) : Int)]) := by
  simp [eachE, EffI.run, eachB]

/-- THEOREM (615.11, 615.7): a creature's shield applies only to damage dealt to that creature -/
theorem shield_own (t u n a k : Nat) (hu : u ≠ t) : (shRep t a k).applies (.dmg u n) = false := by
  simp [shRep, hu]

/-- THEOREM (615.11, 615.7): depleting one shield (by its tag) leaves the other creatures' shields as they
were: the write-back changes a record only by what its own tag prevented -/
theorem deplete_own (tr : List (Nat × Nat × Nat)) (x : Nat → List (List Int)) (t a k : Int) (hk : used k.toNat tr = 0) :
    [t, a, k] ∈ x shTag → [t, max 0 (a - 0), k] ∈ shW tr x shTag := by
  intro hm
  simp only [shW, if_true]
  exact List.mem_map.mpr ⟨[t, a, k], hm, by simp [hk]⟩

end CR.CovW3_W1e

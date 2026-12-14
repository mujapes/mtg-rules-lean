import CR.ReplGame
/-!
# W3: "prevent the next N damage that would be dealt to each of [creatures]" (615.11)

R8 (Game.repW deleted): a prevention shield is a row of the game's one replacement list (tag 70,
ReplGame.RRow): [src -1, not self, pattern 0 (damage to an object), object t, any source, -, act 1 prevent up
to N, N, 0, lasting, not one-shot]. The effect for several untargeted creatures writes ONE row per creature, so
each creature has its own shield: a shield applies only to damage to its creature, and the write-back of the
one step (615.7, ReplGame.wbRow) changes only the rows the event used.
-/
namespace CR.CovW3_W1e
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame

/-- the shield row for object t -/
def shRow (t N : Nat) : List Int := [-1, 0, 0, (t : Int), -1, -1, 1, (N : Int), 0, -1, 0]

/-- 615.11: one shield row per creature -/
def eachB (ts : List Nat) (N : Nat) (g : Game) : Game :=
  { g with ext := fun x => if x = rTag then g.ext x ++ ts.map (fun t => shRow t N) else g.ext x }

def eachE (ts : List Nat) (N : Nat) : EffI := .book (eachB ts N) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- THEOREM (615.11): resolving the effect adds a shield row for each of the creatures, with the full N each -/
theorem each_shield (ts : List Nat) (N : Nat) (g : Game) :
    ((eachE ts N).run g).ext rTag = g.ext rTag ++ ts.map (fun t => shRow t N) := by
  simp [eachE, EffI.run, eachB]

/-- THEOREM (615.11, 615.7): a creature's shield applies only to damage dealt to that creature -/
theorem shield_own (g : Game) (k t u N s n : Nat) (rr : RRow) (hp : parse (shRow t N) = some rr) (hu : u ≠ t) :
    (rowRep g k rr).applies (.prim s (.dmg u n)) = false := by
  simp [shRow, parse] at hp; subst hp
  have hf : flt (t : Int) u = false := by simp [flt]; omega
  simp [rowRep, pmatchG, pmatch, hf]

/-- THEOREM (615.11, 615.7): the write-back leaves a shield row the event did not use exactly as it was -/
theorem deplete_own (tr : List (Nat × Nat × Nat)) (row : List Int) (i : Nat) (h : tr.find? (·.1 == 3 * i) = none) :
    wbRow tr (row, i) = some row := by
  unfold wbRow; rw [h]

end CR.CovW3_W1e

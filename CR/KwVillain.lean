import CR.ResolveInfo
/-!
# 701.55 villainous choice on the loop's effects (R24)

* 701.55a "faces a villainous choice — A, or B": the player chooses, then every action of the
          chosen option is performed: `villainE pl k a b` = `EffI.choose` with two options
* 701.55b an illegal or impossible option may be chosen (exception to 608.2d): `imp = true`, so
          the recorded pick is taken whatever the game allows (villain_any)
* 701.55c a replacement making a player face it more times: the whole process again, one at a
          time (`villainTimes`, each time its own choice key)
* 701.55d several players: each faces it in turn, APNAP order given by the list (`villainEach`)
-/
namespace CR.KwVillain
open CR CR.Gm CR.GameValid CR.ResolveInfo

/-- feasibility is not checked (701.55b) -/
def villainE (pl k : Nat) (a b : EffI) : EffI :=
  .choose pl k true 0 2 (fun _ _ => true) (fun i => if i = 0 then a else b)

/-- 701.55a: option A chosen: exactly A happens -/
theorem villain_a (pl k : Nat) (a b : EffI) (g : Game) (h : g.picks (pl, k) = 0) : (villainE pl k a b).run g = a.run g := by
  unfold villainE; rw [choose_pick _ _ _ _ _ _ _ _ (by omega) rfl, h]; rfl

theorem villain_b (pl k : Nat) (a b : EffI) (g : Game) (h : g.picks (pl, k) = 1) : (villainE pl k a b).run g = b.run g := by
  unfold villainE; rw [choose_pick _ _ _ _ _ _ _ _ (by omega) rfl, h]; rfl

/-- 701.55b: whatever the feasibility test of the options says, a recorded pick (0 or 1) is the
option performed: the impossible option may be chosen -/
theorem villain_any (pl k : Nat) (f : Game → Nat → Bool) (o : Nat → EffI) (g : Game) (h : g.picks (pl, k) < 2) :
    (EffI.choose pl k true 0 2 f o).run g = (o (g.picks (pl, k))).run g := by
  rw [choose_run]; unfold pickC; simp [h]

/-- 701.55c: n more times, each time the whole choice again with its own key -/
def villainTimes (pl : Nat) (ks : List Nat) (a b : EffI) : EffI := ks.foldr (fun k e => .seq (villainE pl k a b) e) (.prims 0 [])

theorem villainTimes_cons (pl k : Nat) (ks : List Nat) (a b : EffI) (g : Game) :
    (villainTimes pl (k :: ks) a b).run g = (villainTimes pl ks a b).run ((villainE pl k a b).run g) := rfl

/-- 701.55d: several players, one at a time, in the listed (APNAP) order -/
def villainEach (ps : List (Nat × Nat)) (a b : EffI) : EffI := ps.foldr (fun pk e => .seq (villainE pk.1 pk.2 a b) e) (.prims 0 [])

theorem villainEach_cons (pl k : Nat) (ps : List (Nat × Nat)) (a b : EffI) (g : Game) :
    (villainEach ((pl, k) :: ps) a b).run g = (villainEach ps a b).run ((villainE pl k a b).run g) := rfl

theorem villainEach_nil (a b : EffI) (g : Game) : (villainEach [] a b).run g = g := rfl

end CR.KwVillain

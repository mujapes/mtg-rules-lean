import CR.ResolveInfo
import CR.ReplOne
import CR.ReplGame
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

/-- A replacement adding this many complete repetitions to the instruction. -/
def additionalChoice (tag extra : Nat) : Rep Nat where
  tag := tag
  tier := 5
  applies := fun _ => true
  rewrite := fun count => some (count + extra)

/-- The instruction proposes one choice. The affected player orders its
replacement effects using the supplied decision key. -/
def villainChoiceCount (rows : Game → Nat → List (Rep Nat)) (player replacementKey : Nat)
    (g : Game) : Nat :=
  ((replace (fun _ _ => g.picks (player, replacementKey)) (rows g player) 1).1).getD 0

/-- 701.55c: after applying replacements to the instruction, complete one
choice before making the next, using a different decision key each time. -/
def villainReplaced (rows : Game → Nat → List (Rep Nat)) (player replacementKey firstChoice : Nat)
    (a b : EffI) : EffI :=
  .look (villainChoiceCount rows player replacementKey) fun count =>
    villainTimes player ((List.range count).map (firstChoice + ·)) a b

theorem villain_replacement_times (rows : Game → Nat → List (Rep Nat)) (player replacementKey firstChoice : Nat)
    (a b : EffI) (g : Game) :
    (villainReplaced rows player replacementKey firstChoice a b).run g =
      (villainTimes player ((List.range (villainChoiceCount rows player replacementKey g)).map
        (firstChoice + ·)) a b).run g := rfl

theorem villain_additional_once (row extra player replacementKey : Nat) (g : Game) :
    villainChoiceCount (fun _ _ => [additionalChoice row extra]) player replacementKey g = 1 + extra := by
  unfold villainChoiceCount replace
  simp [replaceF, cands, additionalChoice, List.getD_getElem?]

/-- 701.55d: several players, one at a time, in the listed (APNAP) order -/
def villainEach (ps : List (Nat × Nat)) (a b : EffI) : EffI := ps.foldr (fun pk e => .seq (villainE pk.1 pk.2 a b) e) (.prims 0 [])

theorem villainEach_cons (pl k : Nat) (ps : List (Nat × Nat)) (a b : EffI) (g : Game) :
    (villainEach ((pl, k) :: ps) a b).run g = (villainEach ps a b).run ((villainE pl k a b).run g) := rfl

theorem villainEach_nil (a b : EffI) (g : Game) : (villainEach [] a b).run g = g := rfl

def villainPlayerOrder (g : Game) (players : List Nat) : List Nat :=
  let rank := triggerOrderKey g g.pls.length g.apl
  players.mergeSort fun p q => decide (rank p ≤ rank q)

theorem villainPlayerOrder_apnap (g : Game) (players : List Nat) :
    let rank := triggerOrderKey g g.pls.length g.apl
    (villainPlayerOrder g players).Pairwise (fun p q => rank p ≤ rank q) ∧
      (villainPlayerOrder g players).Perm players := by
  let rank := triggerOrderKey g g.pls.length g.apl
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have sorted := List.pairwise_mergeSort (le := fun p q => decide (rank p ≤ rank q))
    (fun _ _ _ hp hq => decide_eq_true (Nat.le_trans (of_decide_eq_true hp) (of_decide_eq_true hq)))
    (fun _ _ => by simp; omega) players
  exact sorted.imp (fun h => of_decide_eq_true h)

def villainAcross (rows : Game → Nat → List (Rep Nat)) (players : List Nat)
    (replacementKey firstChoice : Nat) (a b : EffI) : EffI :=
  ReplGame.lookL (fun g => villainPlayerOrder g players) fun ordered =>
    ordered.foldr (fun player rest => .seq (villainReplaced rows player replacementKey firstChoice a b) rest)
      (.prims 0 [])

theorem villainAcross_apnap (rows : Game → Nat → List (Rep Nat)) (players : List Nat)
    (replacementKey firstChoice : Nat) (a b : EffI) (g : Game) :
    (villainAcross rows players replacementKey firstChoice a b).run g =
      ((villainPlayerOrder g players).foldr
        (fun player rest => EffI.seq (villainReplaced rows player replacementKey firstChoice a b) rest)
        (EffI.prims 0 [])).run g := ReplGame.lookL_run _ _ _

end CR.KwVillain

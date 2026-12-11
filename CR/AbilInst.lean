import CR.LayerStoreAll
/-!
# Abilities by instance (core item 3, 12-11 late): what Game.abNow gives the loop

The loop's activation, mana-ability and loyalty lookups (GameValidP3.Move.apply, GameValidAllP4.actBlocked /
loyUsed) read `abNow R.ab g o.p` / `abNow R.mab g o.p`: the abilities of the object's LAYER-1 name (copies),
none face down, then the rank-13 store rows (grant / lose all / lose one) in timestamp order.
All theorems are about every game, every object and every card table.
-/
namespace CR.AbilInst
open CR CR.Gm

variable {β : Type}

/-- THEOREM (707.2 + 113): an object that is not face down and has no ability rows has exactly the abilities of
its layer-1 name: a copy has the abilities of what it copies -/
theorem abNow_l1 (tab : Nat → List β) (g : Game) (s : SB.Perm) (hd : g.down.any (·.1 == s.id) = false)
    (hr : abRows g s.id = []) : abNow tab g s = tab (l1 g s).name := by
  unfold abNow abInst; rw [hr, List.foldl_nil]; unfold abBase; rw [hd]
  simp [List.map_map, Function.comp_def, List.zipIdx_map_fst]

/-- THEOREM (708.2a): a face-down object with no ability rows has no abilities from its card -/
theorem abNow_down (tab : Nat → List β) (g : Game) (s : SB.Perm) (hd : g.down.any (·.1 == s.id) = true)
    (hr : abRows g s.id = []) : abNow tab g s = [] := by
  unfold abNow abInst; rw [hr, List.foldl_nil]; unfold abBase; rw [hd]; rfl

/-- THEOREM (113.3, 613.1f): after the newest "loses all abilities" row, the object has exactly the abilities
granted by the rows after it (in timestamp order); its printed abilities and earlier grants are gone -/
theorem abNow_lose_all (tab : Nat → List β) (g : Game) (s : SB.Perm) (pre post : List (Nat × Nat × Nat × Nat))
    (ts nm k : Nat) (hr : abRows g s.id = pre ++ (ts, 1, nm, k) :: post) :
    abNow tab g s = (post.foldl (abStep tab) []).map (·.2.2) := by
  unfold abNow abInst; rw [hr, abInst_lose]

/-- THEOREM (613.1f, 113.2c): an object with one grant row of ability k of card nm (and not face down) has its
layer-1 abilities followed by the granted one -/
theorem abNow_grant (tab : Nat → List β) (g : Game) (s : SB.Perm) (hd : g.down.any (·.1 == s.id) = false)
    (ts nm k : Nat) (a : β) (hr : abRows g s.id = [(ts, 0, nm, k)]) (ha : (tab nm)[k]? = some a) :
    abNow tab g s = tab (l1 g s).name ++ [a] := by
  unfold abNow abInst; rw [hr]; unfold abBase; rw [hd]
  simp [abStep, ha, List.map_map, Function.comp_def, List.zipIdx_map_fst]

/-- THEOREM (613.1f, 113): an object losing instance (nm, k) keeps every other instance -/
theorem abStep_lose_one (tab : Nat → List β) (l : List (Nat × Nat × β)) (ts nm k : Nat) :
    abStep tab l (ts, 2, nm, k) = l.filter fun x => !(x.1 == nm && x.2.1 == k) := rfl

/-! ## The effects that write ability rows -/

/-- the row: object t, mode md (0 gain, 1 lose all, 2 lose one), ability k of card nm, timestamp = next object
number, until cleanup if eot -/
def abRow (t : Game → Nat) (md : Nat) (nm k : Nat) (eot : Bool) (g : Game) : List Int :=
  [(t g : Int), abRk, md, nm, (g.fresh : Int), if eot then (g.cleanups : Int) else -1, k]

def abE (t : Game → Nat) (md nm k : Nat) (eot : Bool) : GameValid.EffI := LayerStoreAll.rowE (abRow t md nm k eot)


/-- THEOREM (113.3, 603.2, on the loop's trigger collection GameTrig.fires): an object with a live "loses all
abilities" row has no functioning abilities: none of its card's triggered abilities triggers -/
theorem lost_no_trig (g : Game) (o : GO) (h : lostAll g o.p.id = true) : hasAbil g o = false := by
  simp [hasAbil, h]

end CR.AbilInst

import CR.ExtStore
import CR.Venture
/-!
# 309 dungeons on the real loop (R107, GAPS 311 (a)) — a LEAF module

The venture state of each player lives in the game (Game.ext tag 24, rows [player, dungeon, room,
completed]; dungeon -1 = no dungeon card in the command zone). "Venture into the dungeon" (701.49)
is a generic effect of the loop (`ventureE`), bookkeeping only, so every loop invariant holds.
Reading the state back (`stOf`) gives exactly CR.Dng.venture (Venture.lean) for the venturing
player and leaves every other player's state alone.

* 309.2a/309.4a no dungeon in the command zone: choose one, marker on its topmost room
* 309.3   one dungeon per player in the command zone: the state is one (dungeon, room) or none;
          a venture that does not complete keeps the same dungeon
* 309.5/309.5a not on the bottommost room: the marker moves along one arrow
* 309.5b  on the bottommost room: that dungeon is removed (completed), then a new one starts
-/
namespace CR.DungeonLoop
open CR CR.Gm CR.GameValid CR.Ext CR.Dng

def dngTag : Nat := 24

def enc (pl : Nat) (s : Dng.St) : List Int :=
  match s.cur with
  | none => [(pl : Int), -1, 0, (s.completed : Int)]
  | some (d, r) => [(pl : Int), (d : Int), (r : Int), (s.completed : Int)]

def dec : List Int → Dng.St
  | [_, d, r, c] => { cur := if d < 0 then none else some (d.toNat, r.toNat), completed := c.toNat }
  | _ => { cur := none }

theorem dec_enc (pl : Nat) (s : Dng.St) : dec (enc pl s) = s := by
  cases s with
  | mk cur c =>
    cases cur with
    | none => simp [enc, dec]
    | some x => obtain ⟨d, r⟩ := x; simp [enc, dec]

def rowsOf (g : Game) (pl : Nat) : List (List Int) := (get g dngTag).filter (·.head? == some (pl : Int))

theorem rowsOf_put_self (g : Game) (pl : Nat) (row : List Int) (h : row.head? = some (pl : Int)) :
    rowsOf (put g dngTag row) pl = rowsOf g pl ++ [row] := by
  simp only [rowsOf, get_put, List.filter_append]; simp [h]

theorem rowsOf_put_other (g : Game) (q : Nat) (row : List Int) (h : (row.head? == some (q : Int)) = false) :
    rowsOf (put g dngTag row) q = rowsOf g q := by
  simp only [rowsOf, get_put, List.filter_append]; simp [h]

/-- a player's venture state in the game: the last record for that player -/
def stOf (g : Game) (pl : Nat) : Dng.St := match (rowsOf g pl).getLast? with
  | some row => dec row
  | none => { cur := none }

/-- 701.49: the player ventures (pick = chosen dungeon if one is needed, nxt = chosen room) -/
def ventureB (ds : Nat → Dungeon) (pl pick nxt : Nat) (g : Game) : Game :=
  put g dngTag (enc pl (venture ds pick nxt (stOf g pl)))

theorem ventureB_book (ds pl pick nxt) : BookOnly (ventureB ds pl pick nxt) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def ventureE (ds : Nat → Dungeon) (pl pick nxt : Nat) : EffI :=
  .gen (fun _ o => o) (ventureB ds pl pick nxt) (fun _ => kept_id) (ventureB_book ds pl pick nxt)

/-- THEOREM (701.49 on the loop): after the effect the player's state is exactly one venture step -/
theorem run_st (ds pl pick nxt) (g : Game) :
    stOf ((ventureE ds pl pick nxt).run g) pl = venture ds pick nxt (stOf g pl) := by
  show stOf { ventureB ds pl pick nxt g with objs := g.objs.map (fun o => o) } pl = _
  have : (enc pl (venture ds pick nxt (stOf g pl))).head? = some (pl : Int) := by
    unfold enc; split <;> rfl
  show stOf (ventureB ds pl pick nxt g) pl = _
  unfold ventureB; generalize venture ds pick nxt (stOf g pl) = t at this ⊢
  unfold stOf; rw [rowsOf_put_self _ _ _ this, List.getLast?_concat]; exact dec_enc _ _

/-- THEOREM: venturing changes no other player's dungeon state -/
theorem run_other (ds pl pick nxt) (g : Game) (q : Nat) (hq : q ≠ pl) :
    stOf ((ventureE ds pl pick nxt).run g) q = stOf g q := by
  show stOf { ventureB ds pl pick nxt g with objs := g.objs.map (fun o => o) } q = _
  have : ((enc pl (venture ds pick nxt (stOf g pl))).head? == some (q : Int)) = false := by
    unfold enc; split <;> simp <;> omega
  show stOf (ventureB ds pl pick nxt g) q = _
  unfold ventureB; generalize venture ds pick nxt (stOf g pl) = t at this ⊢
  unfold stOf; rw [rowsOf_put_other _ _ _ this]

/-- THEOREM: venturing is knowledge of the game only: no object changes -/
theorem run_objs (ds pl pick nxt) (g : Game) : ((ventureE ds pl pick nxt).run g).objs = g.objs := by
  show g.objs.map (fun o => o) = g.objs; simp

/-- THEOREM (309.2a, 309.4a): a player without a dungeon in the command zone who ventures puts the
chosen dungeon there with the venture marker on its topmost room -/
theorem run_start (ds pl pick nxt) (g : Game) (h : (stOf g pl).cur = none) :
    (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (pick, 0) := by
  rw [run_st]; exact start_top ds pick nxt _ h

/-- THEOREM (309.5, 309.5a): not on the bottommost room: the marker moves along an arrow to the
chosen room of the same dungeon -/
theorem run_arrow (ds pl pick nxt) (g : Game) (d r : Nat) (h : (stOf g pl).cur = some (d, r))
    (hx : (ds d).exits r ≠ []) (ok : ventureOK ds nxt (stOf g pl) = true) :
    (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (d, nxt) ∧ nxt ∈ (ds d).exits r := by
  rw [run_st]; exact follows_arrow ds pick nxt d r _ h hx ok

/-- THEOREM (309.5b): on the bottommost room: the dungeon is removed from the game (counted as
completed) and the chosen new dungeon starts at its topmost room -/
theorem run_bottom (ds pl pick nxt) (g : Game) (d r : Nat) (h : (stOf g pl).cur = some (d, r))
    (hx : (ds d).exits r = []) :
    (stOf ((ventureE ds pl pick nxt).run g) pl).completed = (stOf g pl).completed + 1 ∧
    (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (pick, 0) := by
  rw [run_st]; exact bottom_completes ds pick nxt d r _ h hx

/-- THEOREM (309.3): a player never has a second dungeon: while the marker is not on the bottommost
room, venturing keeps the same dungeon card whatever dungeon the player would choose -/
theorem run_one_dungeon (ds pl pick nxt) (g : Game) (d r : Nat) (h : (stOf g pl).cur = some (d, r))
    (hx : (ds d).exits r ≠ []) :
    ∃ r', (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (d, r') := by
  rw [run_st]; exact ⟨nxt, by simp [venture, h, hx]⟩

end CR.DungeonLoop

import CR.Game
import CR.CounterMove
/-!
# 122 counters on the whole-game state (GAPS 306: CounterMove wired to Game)

The counters the real `Game` stores per permanent (SB.Perm fields) form a `Ctr.Board`:
kind 0 = plus-one (`plus`), 1 = minus-one (`minus`), 2 = loyalty, 3 = defense, 4 = lore.
`board g o k` = the count of kind k on the battlefield object with id o (the first such object;
0 if none). `gput`/`gremove`/`gmove` are the 122.5/122.8 operations on the Game itself, and every
theorem of CounterMove carries over because the Game operations ARE the board operations
(`board_gput`, `board_gremove`, `board_gmove`). The 122.5 "still in the expected zone" condition
is read from the Game (on the battlefield). Other kinds (shield, stun, finality, keyword counters,
which Perm keeps as bits or not at all) are not counted here: GAPS 306.
-/
namespace CR.CG
open CR CR.Gm

/-- kinds the Game counts -/
def kinds : Nat := 5

def cnt (p : SB.Perm) : Nat → Nat
  | 0 => p.plus | 1 => p.minus | 2 => p.loyalty | 3 => p.defense | 4 => p.lore | _ => 0

def setCnt (p : SB.Perm) : Nat → Nat → SB.Perm
  | 0, n => { p with plus := n } | 1, n => { p with minus := n } | 2, n => { p with loyalty := n }
  | 3, n => { p with defense := n } | 4, n => { p with lore := n } | _, _ => p

theorem setCnt_id (p : SB.Perm) (k n : Nat) : (setCnt p k n).id = p.id := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _+5 => rfl

theorem cnt_setCnt (p : SB.Perm) (k n j : Nat) (hk : k < kinds) :
    cnt (setCnt p k n) j = if j = k then n else cnt p j := by
  unfold kinds at hk
  match k, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, _+5 => simp [cnt, setCnt]
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, _+5 => simp [cnt, setCnt]
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, _+5 => simp [cnt, setCnt]
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, _+5 => simp [cnt, setCnt]
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, _+5 => simp [cnt, setCnt]
  | _+5, _ => omega

/-- the battlefield object with id o -/
def isO (o : Nat) (x : GO) : Bool := x.p.id == o && onBf x

/-- the Game's counters as a Board -/
def board (g : Game) : Ctr.Board := fun o k =>
  match g.objs.find? (isO o) with
  | some x => cnt x.p k
  | none => 0

/-- change the count of kind k on battlefield object o -/
def gset (g : Game) (o k : Nat) (f : Nat → Nat) : Game :=
  { g with objs := g.objs.map (fun x => if isO o x then { x with p := setCnt x.p k (f (cnt x.p k)) } else x) }

def gput (g : Game) (o k n : Nat) : Game := gset g o k (· + n)
def gremove (g : Game) (o k n : Nat) : Game := gset g o k (· - n)

theorem isO_upd (o o' k : Nat) (f : Nat → Nat) :
    (isO o' ∘ fun x : GO => if isO o x then { x with p := setCnt x.p k (f (cnt x.p k)) } else x) = isO o' := by
  funext x
  simp only [Function.comp_apply]; split <;> simp [isO, onBf, setCnt_id]

theorem board_gset (g : Game) (o k : Nat) (f : Nat → Nat) (hk : k < kinds) (o' j : Nat) :
    board (gset g o k f) o' j = if o' = o ∧ j = k ∧ (g.objs.find? (isO o)).isSome then f (board g o' j) else board g o' j := by
  simp only [board, gset, List.find?_map, isO_upd]
  cases hf : g.objs.find? (isO o') with
  | none =>
    by_cases ho : o' = o
    · subst ho; simp [hf]
    · simp [ho]
  | some x =>
    have hx := List.find?_some hf
    simp only [Option.map_some]
    by_cases ho : o' = o
    · subst ho
      simp only [hx, ite_true, hf, Option.isSome_some, and_true]
      rw [cnt_setCnt _ _ _ _ hk]
      by_cases hj : j = k <;> simp [hj]
    · have : isO o x = false := by
        cases hb : isO o x; rfl; exfalso; simp [isO] at hx hb; exact ho (hx.1.symm.trans hb.1)
      simp [this, ho]

/-- 122.1/122.8: putting n counters on the Game = Ctr.put on its board (o on the battlefield) -/
theorem board_gput (g : Game) (o k n : Nat) (hk : k < kinds) (hon : (g.objs.find? (isO o)).isSome) :
    board (gput g o k n) = Ctr.put (board g) o k n := by
  funext o' j
  simp only [gput, board_gset _ _ _ _ hk, Ctr.put, hon, and_true]

theorem board_gremove (g : Game) (o k n : Nat) (hk : k < kinds) (hon : (g.objs.find? (isO o)).isSome) :
    board (gremove g o k n) = Ctr.remove (board g) o k n := by
  funext o' j
  simp only [gremove, board_gset _ _ _ _ hk, Ctr.remove, hon, and_true]

/-- 122.5 on the Game: the expected zone is the battlefield, read from the Game -/
def ctx (g : Game) (canHave : Nat → Nat → Bool) : Ctr.Ctx :=
  { inZone := fun o => (g.objs.find? (isO o)).isSome, canHave := fun o k => canHave o k && decide (k < kinds) }

/-- 122.5: move one counter of kind k from a to c in the Game -/
def gmove (g : Game) (canHave : Nat → Nat → Bool) (a c k : Nat) : Game :=
  if Ctr.canMove (ctx g canHave) (board g) a c k then gput (gremove g a k 1) c k 1 else g

theorem gremove_on (g : Game) (a k n o : Nat) :
    ((gremove g a k n).objs.find? (isO o)).isSome = (g.objs.find? (isO o)).isSome := by
  simp only [gremove, gset, List.find?_map, Option.isSome_map]; rw [isO_upd a o k (· - n)]

/-- the Game's move IS CounterMove's move on its board: all of 122.5 (move_same, move_no_counter,
move_cant_have, move_gone, move_ok, move_conserve, move_others) holds for the Game -/
theorem board_gmove (g : Game) (canHave : Nat → Nat → Bool) (a c k : Nat) :
    board (gmove g canHave a c k) = Ctr.move (ctx g canHave) (board g) a c k := by
  unfold gmove Ctr.move
  by_cases h : Ctr.canMove (ctx g canHave) (board g) a c k = true
  · simp only [h, ite_true]
    simp only [Ctr.canMove, ctx, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < kinds := h.1.1.2.2
    rw [board_gput _ _ _ _ hk (by rw [gremove_on]; exact h.2), board_gremove _ _ _ _ hk h.1.2]
  · simp only [h]; rfl

/-- 122.5: a move that fails leaves the Game unchanged (not just the counts) -/
theorem gmove_fail (g : Game) (canHave : Nat → Nat → Bool) (a c k : Nat)
    (h : Ctr.canMove (ctx g canHave) (board g) a c k = false) : gmove g canHave a c k = g := by
  simp [gmove, h]

/-- 122.5 conservation on the real Game -/
theorem gmove_conserve (g : Game) (canHave : Nat → Nat → Bool) (a c k : Nat) :
    board (gmove g canHave a c k) a k + board (gmove g canHave a c k) c k = board g a k + board g c k := by
  rw [board_gmove]; exact Ctr.move_conserve _ _ _ _ _

/-- counters move only between permanents: an object in another zone never gains or loses one -/
theorem gmove_offbf (g : Game) (canHave : Nat → Nat → Bool) (a c k : Nat)
    (h : (g.objs.find? (isO a)).isSome = false ∨ (g.objs.find? (isO c)).isSome = false) :
    gmove g canHave a c k = g := by
  apply gmove_fail; cases h with
  | inl h => simp [Ctr.canMove, ctx, h]
  | inr h => simp [Ctr.canMove, ctx, h]

/-- every Game operation here changes counts only: zones, owners, ids and the rest of the Game stay -/
theorem gset_zones (g : Game) (o k : Nat) (f : Nat → Nat) :
    (gset g o k f).objs.map (fun x => (x.zone, x.owner, x.p.id)) = g.objs.map (fun x => (x.zone, x.owner, x.p.id)) := by
  simp only [gset, List.map_map]
  apply List.map_congr_left; intro x _
  by_cases h : isO o x = true <;> simp [h, setCnt_id]

end CR.CG

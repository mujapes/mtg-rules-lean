import CR.GameValidAllP2
/-!
# 701.36 populate / 701.35 detain
* populate: choose a creature token you control, create a token that's a copy of it (707);
  no such token => nothing (701.36a,b)
* detain: until your next turn, that permanent can't attack or block and its activated
  abilities can't be activated (701.35a); detaining again changes nothing
-/
namespace CR.Pop

structure Tok where
  id : Nat
  token : Bool
  creature : Bool
  yours : Bool
  vals : Nat          -- copiable values (707.2) as one id

def popOK (t : Tok) : Bool := t.token && t.creature && t.yours

def populate (perms : List Tok) (chosen : Nat) (fresh : Nat) : List Tok :=
  match perms.find? (fun t => t.id == chosen && popOK t) with
  | some t => perms ++ [{ t with id := fresh }]
  | none => perms

theorem populate_copy (perms : List Tok) (c f : Nat) (t : Tok) (h : perms.find? (fun t => t.id == c && popOK t) = some t) :
    populate perms c f = perms ++ [{ t with id := f }] ∧ popOK t = true := by
  refine ⟨by simp [populate, h], ?_⟩
  have := List.find?_some h; simp at this; exact this.2

theorem populate_none (perms : List Tok) (c f : Nat) (h : ∀ t ∈ perms, popOK t = false) : populate perms c f = perms := by
  have : perms.find? (fun t => t.id == c && popOK t) = none := by
    apply List.find?_eq_none.mpr; intro t ht; simp [h t ht]
  simp [populate, this]

/-- detain: a set of detained ids, cleared at the detainer's next turn -/
def detain (d : List Nat) (x : Nat) : List Nat := if d.contains x then d else x :: d
def canAttackBlock (d : List Nat) (x : Nat) : Bool := !d.contains x

theorem detain_stops (d : List Nat) (x : Nat) : canAttackBlock (detain d x) x = false := by
  unfold detain canAttackBlock; split <;> simp_all
theorem detain_twice (d : List Nat) (x : Nat) : detain (detain d x) x = detain d x := by
  unfold detain; split <;> simp_all

/-- full detain record: (permanent, detaining player); ends as that player's next turn begins -/
def detainP (d : List (Nat × Nat)) (x p : Nat) : List (Nat × Nat) := if d.contains (x, p) then d else (x, p) :: d
def blocked (d : List (Nat × Nat)) (x : Nat) : Bool := d.any (·.1 == x)
/-- 701.35a: no attack, no block, no activated abilities while detained -/
def canAct (d : List (Nat × Nat)) (x : Nat) : Bool := !blocked d x
def turnBegins (d : List (Nat × Nat)) (p : Nat) : List (Nat × Nat) := d.filter (·.2 != p)

theorem detainP_stops (d : List (Nat × Nat)) (x p : Nat) : canAct (detainP d x p) x = false := by
  unfold detainP canAct blocked; split
  · rename_i h; simp only [Bool.not_eq_false', List.any_eq_true]; exact ⟨(x, p), by simpa using h, by simp⟩
  · simp

/-- detained only by p: free again when p's next turn begins -/
theorem freed_next_turn (d : List (Nat × Nat)) (x p : Nat) (h : ∀ e ∈ d, e.1 = x → e.2 = p) :
    canAct (turnBegins (detainP d x p) p) x = true := by
  unfold canAct blocked turnBegins detainP
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_filter]
  intro e he; split at he
  · have := h e he.1; intro hx; simp at hx; simp [this hx] at he
  · rcases List.mem_cons.mp he.1 with r | r
    · subst r; simp at he
    · have := h e r; intro hx; simp at hx; simp [this hx] at he
/-! ## Detain on the live game -/

open CR.Gm CR.GameValid CR.GameValidAll

def detainGame (target player : Nat) (g : Game) : Game :=
  if (findBf g target).isSome && !isOut g target then
    let row := [(target : Int), (player : Int)]
    { g with ext := fun tag =>
        if tag == detainTag && !(g.ext tag).contains row then g.ext tag ++ [row] else g.ext tag }
  else g

private theorem detainGame_book (target player : Nat) : BookOnly (detainGame target player) := by
  intro g
  unfold detainGame
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def detainEffect (target player : Nat) : EffI :=
  .book (detainGame target player) (detainGame_book target player)

theorem detainGame_active (target player : Nat) (g : Game)
    (present : (findBf g target).isSome = true) (phasedIn : isOut g target = false) :
    detained ((detainEffect target player).run g) target = true := by
  let row : List Int := [(target : Int), (player : Int)]
  have base : (detainEffect target player).run g = detainGame target player g := rfl
  rw [base]
  simp only [detainGame, present, phasedIn, Bool.not_false, Bool.and_self, ite_true, detained,
    beq_self_eq_true, Bool.true_and]
  by_cases existing : row ∈ g.ext detainTag
  · have inRows : (g.ext detainTag).contains row = true := List.contains_iff_mem.mpr existing
    rw [show ([(target : Int), (player : Int)] : List Int) = row from rfl, inRows]
    simpa using List.any_eq_true.mpr ⟨row, existing, show
      (match row with | [id, _] => id == (target : Int) | _ => false) = true from by simp [row]⟩
  · have notInRows : (g.ext detainTag).contains row = false := by simpa using existing
    rw [show ([(target : Int), (player : Int)] : List Int) = row from rfl, notInRows]
    simp [List.any_append, row]

theorem detain_ends_on_next_turn (steps : List TurnPos) (table : Nat) (pos : TurnPos) (fs : FS)
    (newTurn : pos.turn ≠ fs.pos.turn) :
    (withXqT steps table pos fs).g.ext detainTag =
      endDetains fs.ps.s.g pos.active (crossedDepartures fs.ps.s.g table fs.pos pos) := by
  simp [withXqT, newTurn]

/-- 800.4m: a departed controller's detain expires at the boundary
where their turn would have begun. -/
theorem detain_ends_at_missed_turn (steps : List TurnPos) (table : Nat) (pos : TurnPos) (fs : FS)
    (newTurn : pos.turn ≠ fs.pos.turn) (target player : Nat)
    (missed : player ∈ crossedDepartures fs.ps.s.g table fs.pos pos) :
    [(target : Int), (player : Int)] ∉ (withXqT steps table pos fs).g.ext detainTag := by
  rw [detain_ends_on_next_turn steps table pos fs newTurn]
  simp [endDetains, nextTurnDeadline, missed]

/-- A shared turn begins the departed member's deadline when a living
teammate still takes the team's turn. -/
theorem detain_ends_on_departed_teammate_turn (steps : List TurnPos) (table : Nat) (pos : TurnPos) (fs : FS)
    (newTurn : pos.turn ≠ fs.pos.turn) (target player : Nat)
    (shared : teamTurns fs.ps.s.g = true)
    (same : teamOf fs.ps.s.g pos.active = teamOf fs.ps.s.g player) :
    [(target : Int), (player : Int)] ∉ (withXqT steps table pos fs).g.ext detainTag := by
  rw [detain_ends_on_next_turn steps table pos fs newTurn]
  simp [endDetains, nextTurnDeadline, shared, same]

#guard
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let lost := { live with lost := true }
  let g : Game :=
    { objs := [], pls := [live, live, lost, live], fresh := 6,
      sharedTurnOption := true, team := some (fun p => p / 2),
      ext := fun tag => if tag == detainTag then [[4, 2], [5, 0]] else [] }
  let previous : FS :=
    { pos := ⟨1, 0, .cleanup⟩, ps := { s := { g := g }, active := 0, holder := 0, passes := 0 } }
  let next := (withXqT [] 4 ⟨2, 3, .untap⟩ previous).g
  !detained next 4 && detained next 5

#guard
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let lost := { live with lost := true }
  let g : Game :=
    { objs := [], pls := [live, lost, live], fresh := 4, ext := fun tag =>
      if tag == detainTag then [[3, 1]] else [] }
  let previous : FS :=
    { pos := ⟨1, 0, .cleanup⟩, ps := { s := { g := g }, active := 0, holder := 0, passes := 0 } }
  let next := (withXqT [] 3 ⟨2, 2, .untap⟩ previous).g
  let extra := (withXqT [] 3 ⟨2, 2, .untap⟩ { previous with ps.s.g.xturns := [2] }).g
  detained g 3 && !detained next 3 && detained extra 3

end CR.Pop

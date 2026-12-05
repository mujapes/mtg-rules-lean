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
end CR.Pop

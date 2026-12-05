/-!
# CR 510 — Combat damage

* 510.1a  each attacking creature assigns combat damage equal to its power; an unblocked
          creature assigns all of it to the player/planeswalker it attacks
* 510.1c  a blocked creature assigns its damage among the creatures blocking it (the
          attacking player divides it as they choose); if none remain, it assigns none
          unless an effect says otherwise
* 702.19b trample: the attacker must assign lethal damage to every blocker before any
          excess can be assigned to the player
* 702.2c  deathtouch: any nonzero amount counts as lethal for assignment
* 510.2   all combat damage is dealt simultaneously

Damage assignment is a choice; the rules decide which choices are legal.
-/

namespace CR

structure Attacker where
  power      : Nat
  trample    : Bool
  deathtouch : Bool

/-- one blocker as the attacker sees it: toughness minus damage already marked -/
structure Blocker where
  id   : Nat
  left : Nat      -- lethal damage still needed (702.2: toughness - damage marked)

/-- an assignment: amount to each blocker (same order) and amount to the player -/
structure Assign where
  toBlockers : List Nat
  toPlayer   : Nat

def lethalFor (a : Attacker) (b : Blocker) : Nat :=
  if a.deathtouch then min 1 b.left else b.left

def Assign.total (x : Assign) : Nat := x.toBlockers.foldl (· + ·) 0 + x.toPlayer

/-- 510.1a/c, 702.19b, 702.2c: is this assignment legal? -/
def legal (a : Attacker) (bs : List Blocker) (blocked : Bool) (x : Assign) : Bool :=
  x.toBlockers.length == bs.length &&
  (if !blocked then x.total == a.power && x.toPlayer == a.power            -- 510.1a
   else if bs.isEmpty then x.total == 0                                      -- 510.1c: no blockers left
   else x.total == a.power && (x.toPlayer == 0 ||                          -- 510.1c: divided among blockers
     (a.trample && (x.toBlockers.zip bs).all fun (n, b) => n ≥ lethalFor a b)))   -- 702.19b

/-! ## Theorems -/

/-- 510.1a: all of an attacker's damage is assigned (none lost, none invented), unless it
is blocked and no blockers remain (510.1c: then it assigns none) -/
theorem legal_total (a : Attacker) (bs : List Blocker) (bl : Bool) (x : Assign)
    (h : legal a bs bl x = true) (hk : bl = false ∨ bs ≠ []) : x.total = a.power := by
  unfold legal at h
  cases bl <;> cases bs <;> simp_all

/-- 510.1c: blocked, all blockers gone: no damage assigned -/
theorem blocked_none_left (a : Attacker) (x : Assign) (h : legal a [] true x = true) : x.total = 0 := by
  simp_all [legal]

/-- 510.1a: unblocked -> everything goes to the player -/
theorem unblocked_all_to_player (a : Attacker) (bs : List Blocker) (x : Assign)
    (h : legal a bs false x = true) : x.toPlayer = a.power := by
  simp_all [legal]

/-- 702.19b: a blocked creature without trample never assigns damage to the player -/
theorem no_trample_no_player (a : Attacker) (bs : List Blocker) (x : Assign)
    (ht : a.trample = false) (h : legal a bs true x = true) : x.toPlayer = 0 := by
  cases bs with
  | nil => simp [legal, Assign.total] at h; omega
  | cons b t => simp_all [legal]

/-- 702.19b: trample damage reaches the player only after every blocker got lethal -/
theorem trample_lethal_first (a : Attacker) (bs : List Blocker) (x : Assign)
    (h : legal a bs true x = true) (hp : x.toPlayer ≠ 0) (hne : bs ≠ []) :
    (x.toBlockers.zip bs).all (fun (n, b) => n ≥ lethalFor a b) = true := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b t => simp_all [legal]

/-- 702.2c: with deathtouch, 1 damage is lethal to any blocker that can still die -/
theorem deathtouch_one (a : Attacker) (b : Blocker) (hd : a.deathtouch = true) :
    lethalFor a b ≤ 1 := by
  simp [lethalFor, hd]; omega

/-- 510.2: simultaneous damage — the damage an object ends up with does not depend on
the order the individual assignments are processed in. -/
def markAll (d : List (Nat × Nat)) (i : Nat) : Nat :=
  d.foldl (fun s (j, n) => if j == i then s + n else s) 0

theorem foldl_mark_shift (d : List (Nat × Nat)) (i s : Nat) :
    d.foldl (fun s (j, n) => if j == i then s + n else s) s = s + markAll d i := by
  induction d generalizing s with
  | nil => simp [markAll]
  | cons p t ih =>
    obtain ⟨j, n⟩ := p
    simp only [markAll, List.foldl_cons]
    rw [ih, ih (if j == i then 0 + n else 0)]
    split <;> omega

theorem simultaneous (d e : List (Nat × Nat)) (hp : d.Perm e) (i : Nat) : markAll d i = markAll e i := by
  induction hp with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨j, n⟩ := p
    simp only [markAll, List.foldl_cons]
    rw [foldl_mark_shift, foldl_mark_shift]; exact congrArg _ ih
  | swap p q l =>
    obtain ⟨j, n⟩ := p; obtain ⟨k, m⟩ := q
    simp only [markAll, List.foldl_cons]
    rw [foldl_mark_shift, foldl_mark_shift]
    split <;> split <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end CR

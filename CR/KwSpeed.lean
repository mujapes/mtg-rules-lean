import CR.ExtStore
/-!
# 702.179 Start your engines! / speed, 702.178 max speed (R32) — a LEAF on the extension points

Speed is a per-player record (Game.ext tag 2, rows [player, speed, turn tag of the change, kind (1 = the 702.179d trigger, 0 = other)];
the latest row of a player is their speed; no row = no speed, 702.179b). Effects that set or
increase speed are generic effects (EffI.gen, bookkeeping only), so every loop invariant holds
for them with no further proof. No existing module is edited.

* 702.179b/f: `speed? g pl` (none = no speed), `speedN` (0 for no speed when an effect refers to it)
* 702.179c: increasing a player with no speed by n gives speed n (`incSpeed`). No cap on increases:
  the rule puts the limit of 4 only in the inherent trigger (702.179d "if your speed is less than 4",
  "only once each turn"); HOLES R32-1 (rule text, not an own call)
* 702.179a: start your engines! is a state-based action: a player who controls a permanent with it
  and has no speed gets speed 1 (`engines`, given which permanents have the ability)
* 702.179d: the inherent trigger: one or more opponents lost life during pl's turn, speed < 4,
  only once each turn (`speedUp`, turn tag = Game.cleanups)
* 702.179e / 702.178a: max speed = speed 4; a max speed ability is active exactly then
-/
namespace CR.KwSpeed
open CR CR.Gm CR.GameValid CR.Ext

/-- the extension tag (kernel/notes/ext-tags.md) -/
def spTag : Nat := 2

def rowsOf (g : Game) (pl : Nat) : List (List Int) := (get g spTag).filter fun r => r.head? == some (pl : Int)

/-- 702.179b: a player's speed, none = no speed -/
def speed? (g : Game) (pl : Nat) : Option Nat := (rowsOf g pl).getLast?.map fun r => (r.getD 1 0).toNat

/-- 702.179f: speed for an effect that refers to it -/
def speedN (g : Game) (pl : Nat) : Nat := (speed? g pl).getD 0

/-- 702.179e: max speed -/
def maxSpeed (g : Game) (pl : Nat) : Bool := speedN g pl == 4

/-- 702.178a: a max speed ability of a permanent pl controls is active exactly at max speed -/
def maxActive (g : Game) (pl : Nat) : Bool := maxSpeed g pl

def setSpeedK (g : Game) (pl n k : Nat) : Game := put g spTag [(pl : Int), (n : Int), (g.cleanups : Int), (k : Int)]

def setSpeed (g : Game) (pl n : Nat) : Game := setSpeedK g pl n 0

/-- 702.179c: increase pl's speed by n (no speed counts as 0); no cap (R32-1) -/
def incSpeed (g : Game) (pl n : Nat) : Game := setSpeed g pl (speedN g pl + n)

/-- 702.179a: the state-based action, for permanents marked by `sye` (card data: has start your engines!) -/
def engines (sye : GO → Bool) (g : Game) (pl : Nat) : Game :=
  if g.objs.any (fun o => onBf o && o.p.ctrl == pl && sye o) && (speed? g pl).isNone then setSpeed g pl 1 else g

/-- 702.179d "only once each turn": the inherent trigger already raised pl's speed this turn -/
def trigDone (g : Game) (pl : Nat) : Bool :=
  (rowsOf g pl).any fun r => r.getD 2 (-1) == (g.cleanups : Int) && r.getD 3 0 == 1

/-- 702.179d: opponents of pl lost life this turn (Game.tst marks the turn's first event) -/
def oppLost (g : Game) (pl : Nat) : Bool :=
  (g.evs.drop g.tst).any fun e => match e with
    | .lifeChg p d => p != pl && decide (d < 0)
    | _ => false

/-- 702.179d: the inherent trigger, resolved: pl has speed ≥ 1, it is pl's turn (active), an opponent
lost life this turn, speed < 4, and it has not done so this turn (603.2h, once each turn) -/
def speedUp (g : Game) (ap pl : Nat) : Game :=
  if pl == ap && decide (1 ≤ speedN g pl) && (speed? g pl).isSome && oppLost g pl && decide (speedN g pl < 4) &&
      !trigDone g pl
  then setSpeedK g pl (speedN g pl + 1) 1 else g

/-! ## as generic effects of the loop: bookkeeping only -/

theorem setSpeed_book (pl n : Nat) : BookOnly (fun g => setSpeed g pl n) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def incE (pl n : Nat) : EffI := .gen (fun _ o => o) (fun g => incSpeed g pl n) (fun _ => kept_id) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem speedUp_book (ap pl : Nat) : BookOnly (fun g => speedUp g ap pl) := by
  intro g; dsimp only; unfold speedUp; split
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def speedUpE (ap pl : Nat) : EffI := .gen (fun _ o => o) (fun g => speedUp g ap pl) (fun _ => kept_id) (speedUp_book ap pl)

/-! ## Theorems (all states) -/

theorem rowsOf_setK (g : Game) (pl n k : Nat) : rowsOf (setSpeedK g pl n k) pl = rowsOf g pl ++ [[(pl : Int), (n : Int), (g.cleanups : Int), (k : Int)]] := by
  simp [rowsOf, setSpeedK, get_put, List.filter_append]

theorem rowsOf_set (g : Game) (pl n : Nat) : rowsOf (setSpeed g pl n) pl = rowsOf g pl ++ [[(pl : Int), (n : Int), (g.cleanups : Int), 0]] := by
  simp [setSpeed, rowsOf_setK]

theorem rowsOf_set_other (g : Game) (pl q n : Nat) (h : q ≠ pl) : rowsOf (setSpeed g pl n) q = rowsOf g q := by
  simp [rowsOf, setSpeed, setSpeedK, get_put, List.filter_append]; omega

/-- THEOREM: setting a speed is read back -/
theorem speed_setK (g : Game) (pl n k : Nat) : speed? (setSpeedK g pl n k) pl = some n := by
  simp [speed?, rowsOf_setK]

theorem speed_set (g : Game) (pl n : Nat) : speed? (setSpeed g pl n) pl = some n := speed_setK g pl n 0

/-- THEOREM: one player's speed never changes another's -/
theorem speed_other (g : Game) (pl q n : Nat) (h : q ≠ pl) : speed? (setSpeed g pl n) q = speed? g q := by
  simp [speed?, rowsOf_set_other g pl q n h]

/-- THEOREM (702.179c): a player with no speed increased by n has speed n -/
theorem inc_from_none (g : Game) (pl n : Nat) (h : speed? g pl = none) : speed? (incSpeed g pl n) pl = some n := by
  simp [incSpeed, speed_set, speedN, h]

/-- THEOREM (702.179c, R32-1): an increase effect adds exactly n, with no cap (the rule caps only the trigger) -/
theorem inc_exact (g : Game) (pl n : Nat) : speedN (incSpeed g pl n) pl = speedN g pl + n := by
  simp [incSpeed, speedN, speed_set]

/-- THEOREM (702.179a): start your engines! gives a player with no speed speed 1, and never touches a speed -/
theorem engines_one (sye) (g : Game) (pl : Nat) (hc : g.objs.any (fun o => onBf o && o.p.ctrl == pl && sye o) = true)
    (h : speed? g pl = none) : speed? (engines sye g pl) pl = some 1 := by
  simp [engines, hc, h, speed_set]

theorem engines_keeps (sye) (g : Game) (pl n : Nat) (h : speed? g pl = some n) : engines sye g pl = g := by
  simp [engines, h]

/-- THEOREM (702.179d, 603.2h): the inherent trigger raises speed by exactly one, only below 4 -/
theorem speedUp_inc (g : Game) (ap pl : Nat) :
    speed? (speedUp g ap pl) pl = speed? g pl ∨ (speedN g pl < 4 ∧ speed? (speedUp g ap pl) pl = some (speedN g pl + 1)) := by
  unfold speedUp; split
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .inr ⟨hc.1.2, speed_setK _ _ _ _⟩
  · exact .inl rfl

/-- THEOREM (702.179d/e): speed reached through the inherent trigger never exceeds 4 -/
theorem speedUp_le4 (g : Game) (ap pl : Nat) (h : speedN g pl ≤ 4) : speedN (speedUp g ap pl) pl ≤ 4 := by
  rcases speedUp_inc g ap pl with e | ⟨hl, e⟩
  · simp only [speedN, e]; exact h
  · unfold speedN at hl e ⊢; rw [e]; simp only [Option.getD_some]; omega

/-- THEOREM (702.179d "only once each turn"): after it raised speed this turn, it does nothing more this turn -/
theorem speedUp_once (g : Game) (ap pl : Nat) (hp : pl = ap) :
    speedUp (speedUp g ap pl) ap pl = speedUp g ap pl ∨ speedUp g ap pl = g := by
  by_cases hc : (pl == ap && decide (1 ≤ speedN g pl) && (speed? g pl).isSome && oppLost g pl && decide (speedN g pl < 4) &&
      !trigDone g pl) = true
  · refine .inl ?_
    have e1 : speedUp g ap pl = setSpeedK g pl (speedN g pl + 1) 1 := by unfold speedUp; rw [if_pos hc]
    rw [e1]; unfold speedUp
    have ht : trigDone (setSpeedK g pl (speedN g pl + 1) 1) pl = true := by
      unfold trigDone; rw [rowsOf_setK]; simp [setSpeedK, Ext.put]
    rw [if_neg (by simp [ht])]
  · exact .inr (by unfold speedUp; rw [if_neg hc])

/-- THEOREM (702.179d, R32-1): an increase by another effect does not use up the trigger's once each turn -/
theorem inc_keeps_trig (g : Game) (pl q n : Nat) : trigDone (incSpeed g pl n) q = trigDone g q := by
  by_cases h : q = pl
  · subst h; unfold trigDone incSpeed setSpeed; rw [rowsOf_setK]; simp [setSpeedK, Ext.put]
  · unfold trigDone; rw [show rowsOf (incSpeed g pl n) q = rowsOf g q from rowsOf_set_other g pl q _ h]; simp [incSpeed, setSpeed, setSpeedK, Ext.put]

/-- THEOREM (702.179d): never on another player's turn -/
theorem speedUp_not_turn (g : Game) (ap pl : Nat) (h : pl ≠ ap) : speedUp g ap pl = g := by
  unfold speedUp; rw [if_neg (by simp [h])]

/-- THEOREM (702.178a/702.179e): a max speed ability is active iff the speed is 4 -/
theorem maxActive_iff (g : Game) (pl : Nat) : maxActive g pl = true ↔ speedN g pl = 4 := by
  simp [maxActive, maxSpeed]

/-- 702.179f: the continuation of an effect reading an unset speed receives zero. -/
theorem read_speed_none (g : Game) (pl : Nat) (k : Nat → EffI)
    (unset : speed? g pl = none) :
    (EffI.look (fun state => speedN state pl) k).run g = (k 0).run g := by
  simp [EffI.run, speedN, unset]

/-- THEOREM: the speed effects are generic effects: no object, player or id changes (every loop invariant holds) -/
theorem incE_objs (g : Game) (pl n : Nat) : ((incE pl n).run g).objs = g.objs := by
  show g.objs.map (fun o => o) = g.objs; simp

end CR.KwSpeed

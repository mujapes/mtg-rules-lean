import CR.ExtStore
/-!
# 702.158 space sculptor and sector designations (R32) — a LEAF on Game.ext (tag 4)

A sector designation (alpha 0, beta 1, gamma 2) is a record per permanent (rows [id, sector]; the
latest row of an id counts; a cleared store = no designations). `sc o` = card data "has space
sculptor"; `ch i` = the sector the choosing player picks for creature i (a player choice, 702.158c;
players without a sculptor choose before the other controllers).

* 702.158c: with a space sculptor permanent on the battlefield, every creature on the battlefield
  without a sector gets one (assign_all); creatures that had one keep it (assign_keeps)
* 702.158b: only permanents get one (assign_only_bf); they keep it until no space sculptor permanent
  is on the battlefield, then all are gone (clear_none)
* 702.158d: "each creature in the chosen sector" (inSector)
* 702.158e: same sector is symmetric and transitive (same_symm, same_trans)
All of it is bookkeeping (sector_book): as effects (EffI.gen) every loop invariant holds.
-/
namespace CR.KwSector
open CR CR.Gm CR.GameValid CR.Ext

def secTag : Nat := 4

/-- the sector of permanent i (latest record) -/
def sectorOf (g : Game) (i : Nat) : Option Nat :=
  ((Ext.get g secTag).filter fun r => r.head? == some (i : Int)).getLast?.map fun r => (r.getD 1 0).toNat

def sculptorOn (sc : GO → Bool) (g : Game) : Bool := g.objs.any fun o => onBf o && sc o

private def needsSector (g : Game) (o : GO) : Bool :=
  onBf o && o.p.isCreature && (sectorOf g o.p.id).isNone

/-- The creatures needing a sector now. -/
def needing (g : Game) : List Nat :=
  (g.objs.filter (needsSector g)).map (·.p.id)

def controlsSculptor (sc : GO → Bool) (g : Game) (player : Nat) : Bool :=
  g.objs.any fun o => onBf o && o.p.ctrl == player && sc o

/-- Controllers without a sculptor choose before those who control one.
Within each group choices are in active-player, nonactive-player order. -/
def sectorChoiceRank (sc : GO → Bool) (g : Game) (player : Nat) : Nat :=
  let seats := max 1 g.pls.length
  (if controlsSculptor sc g player then seats else 0) + rank seats g.apl player

theorem sectorChoiceRank_groups (sc : GO → Bool) (g : Game) (first second : Nat)
    (without : controlsSculptor sc g first = false)
    (withSculptor : controlsSculptor sc g second = true) :
    sectorChoiceRank sc g first < sectorChoiceRank sc g second := by
  unfold sectorChoiceRank
  simp only [without, withSculptor, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
  have firstRank : rank (max 1 g.pls.length) g.apl first < max 1 g.pls.length :=
    Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
  exact Nat.lt_of_lt_of_le firstRank (Nat.le_add_right _ _)

def sectorChoiceCards (sc : GO → Bool) (g : Game) : List GO :=
  (g.objs.filter (needsSector g)).mergeSort
    (fun a b => decide (sectorChoiceRank sc g a.p.ctrl ≤ sectorChoiceRank sc g b.p.ctrl))

def sectorChoiceOrder (sc : GO → Bool) (g : Game) : List Nat :=
  (sectorChoiceCards sc g).map (·.p.id)

theorem sectorChoiceOrder_perm (sc : GO → Bool) (g : Game) :
    (sectorChoiceOrder sc g).Perm (needing g) :=
  (List.mergeSort_perm _ _).map _

theorem sectorChoiceCards_ordered (sc : GO → Bool) (g : Game) :
    (sectorChoiceCards sc g).Pairwise
      (fun a b => sectorChoiceRank sc g a.p.ctrl ≤ sectorChoiceRank sc g b.p.ctrl) := by
  let key := fun (o : GO) => sectorChoiceRank sc g o.p.ctrl
  have sorted := List.pairwise_mergeSort (le := fun a b : GO => decide (key a ≤ key b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp; omega) (g.objs.filter (needsSector g))
  exact sorted.imp (fun ordered => by simpa using ordered)

/-- 702.158c: give each creature its chosen sector in the rule's
controller order. Existing sector designations remain in place. -/
def assign (sc : GO → Bool) (ch : Nat → Nat) (g : Game) : Game :=
  if sculptorOn sc g then
    { g with ext := fun t => if t = secTag then
        g.ext t ++ (sectorChoiceOrder sc g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)])
      else g.ext t }
  else g

/-- 702.158b: no space sculptor left: the designations end -/
def clear (sc : GO → Bool) (g : Game) : Game :=
  if sculptorOn sc g then g else { g with ext := fun t => if t = secTag then [] else g.ext t }

/-- 702.158d: the creatures in sector s -/
def inSector (g : Game) (s : Nat) : List Nat :=
  (g.objs.filter fun o => onBf o && o.p.isCreature && sectorOf g o.p.id == some s).map (·.p.id)

/-- 702.158e -/
def same (g : Game) (i j : Nat) : Prop := (sectorOf g i).isSome ∧ sectorOf g i = sectorOf g j

theorem assign_book (sc ch) : BookOnly (assign sc ch) := by
  intro g; unfold assign; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
theorem clear_book (sc) : BookOnly (clear sc) := by
  intro g; unfold clear; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def assignE (sc : GO → Bool) (ch : Nat → Nat) : EffI := .gen (fun _ o => o) (assign sc ch) (fun _ => kept_id) (assign_book sc ch)
def clearE (sc : GO → Bool) : EffI := .gen (fun _ o => o) (clear sc) (fun _ => kept_id) (clear_book sc)

/-- THEOREM: the sector effects change no object (bookkeeping: every loop invariant holds) -/
theorem sector_book (sc ch) (g : Game) : ((assignE sc ch).run g).objs = g.objs ∧ ((clearE sc).run g).objs = g.objs := by
  constructor <;> (show g.objs.map (fun o => o) = g.objs; simp)

theorem rows_assign (sc ch) (g : Game) (h : sculptorOn sc g = true) :
    Ext.get (assign sc ch g) secTag = Ext.get g secTag ++ (sectorChoiceOrder sc g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)]) := by
  simp [assign, h, Ext.get]

/-- THEOREM (702.158c): every creature that needed a sector has one afterwards -/
theorem assign_all (sc ch) (g : Game) (h : sculptorOn sc g = true) (i : Nat) (hi : i ∈ needing g) :
    (sectorOf (assign sc ch g) i).isSome = true := by
  unfold sectorOf; rw [rows_assign sc ch g h]
  have hm : [(i : Int), ((ch i % 3 : Nat) : Int)] ∈ (Ext.get g secTag ++ (sectorChoiceOrder sc g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)])).filter
      (fun r => r.head? == some (i : Int)) := by
    have selected : i ∈ sectorChoiceOrder sc g := (sectorChoiceOrder_perm sc g).mem_iff.mpr hi
    simp only [List.mem_filter, List.mem_append, List.mem_map]
    exact ⟨.inr ⟨i, selected, rfl⟩, by simp⟩
  cases hl : ((Ext.get g secTag ++ (sectorChoiceOrder sc g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)])).filter
      (fun r => r.head? == some (i : Int))).getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hl; rw [hl] at hm; cases hm
  | some r => rfl

/-- Existing assignments are never overwritten by a later assignment round. -/
theorem assign_keeps (sc ch) (g : Game) (present : sculptorOn sc g = true)
    (id old : Nat) (assigned : sectorOf g id = some old) :
    sectorOf (assign sc ch g) id = some old := by
  have excluded : id ∉ needing g := by
    intro pending
    simp only [needing, List.mem_map, List.mem_filter] at pending
    obtain ⟨card, ⟨_, check⟩, same⟩ := pending
    simp [needsSector, same, assigned] at check
  have skipped : ((sectorChoiceOrder sc g).map
      (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)])).filter
      (fun r => r.head? == some (id : Int)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row included
    obtain ⟨i, chosen, rfl⟩ := List.mem_map.mp included
    have differs : i ≠ id := fun equal => excluded
      ((sectorChoiceOrder_perm sc g).mem_iff.mp (equal ▸ chosen))
    simp
    omega
  unfold sectorOf at assigned ⊢
  rw [rows_assign sc ch g present, List.filter_append, skipped, List.append_nil]
  exact assigned

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let printed : SB.Perm :=
    { id := 1, ctrl := 0, name := 10, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let permanent (id controller : Nat) : GO :=
    { zone := .battlefield, p := { printed with id, ctrl := controller } }
  let sculptor := fun o : GO => o.p.id == 15
  let g : Game :=
    { objs := [permanent 1 0, permanent 2 2, permanent 3 1, permanent 15 0],
      pls := [player, player, player], fresh := 16, apl := 0 }
  let assigned := (assignE sculptor (fun id => id % 3)).run g
  (assigned.ext secTag).map List.head? == [some 3, some 2, some 1, some 15] &&
    sectorOf assigned 2 == some 2 && sectorOf assigned 3 == some 0

/-- THEOREM (702.158b): only creatures on the battlefield (permanents) are given one -/
theorem assign_only_bf (g : Game) (i : Nat) (hi : i ∈ needing g) : ∃ o ∈ g.objs, o.p.id = i ∧ onBf o = true := by
  simp only [needing, needsSector, List.mem_map, List.mem_filter, Bool.and_eq_true] at hi
  obtain ⟨o, ⟨ho, ⟨⟨hb, _⟩, _⟩⟩, rfl⟩ := hi; exact ⟨o, ho, rfl, hb⟩

/-- THEOREM (702.158b): no space sculptor: no permanent has a sector any more -/
theorem clear_none (sc) (g : Game) (h : sculptorOn sc g = false) (i : Nat) : sectorOf (clear sc g) i = none := by
  simp [sectorOf, clear, h, Ext.get]

/-- THEOREM (702.158b): while a space sculptor remains, clear changes nothing -/
theorem clear_keeps (sc) (g : Game) (h : sculptorOn sc g = true) : clear sc g = g := by simp [clear, h]

/-- THEOREM (702.158e): same sector is symmetric and transitive -/
theorem same_symm (g : Game) (i j : Nat) (h : same g i j) : same g j i := ⟨h.2 ▸ h.1, h.2.symm⟩
theorem same_trans (g : Game) (i j k : Nat) (h1 : same g i j) (h2 : same g j k) : same g i k := ⟨h1.1, h1.2.trans h2.2⟩

/-- THEOREM (702.158d): a creature is in sector s exactly when it is a creature on the battlefield with that designation -/
theorem inSector_iff (g : Game) (s : Nat) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true) (hc : o.p.isCreature = true)
    (hs : sectorOf g o.p.id = some s) : o.p.id ∈ inSector g s := by
  simp only [inSector, List.mem_map, List.mem_filter]; exact ⟨o, ⟨ho, by simp [hb, hc, hs]⟩, rfl⟩

end CR.KwSector

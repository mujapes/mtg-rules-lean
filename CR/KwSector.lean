import CR.ExtStore
/-!
# 702.158 space sculptor and sector designations (R32) — a LEAF on Game.ext (tag 4)

A sector designation (alpha 0, beta 1, gamma 2) is a record per permanent (rows [id, sector]; the
latest row of an id counts; a cleared store = no designations). `sc o` = card data "has space
sculptor"; `ch i` = the sector the choosing player picks for creature i (a player choice, 702.158c;
the order in which players choose changes only who chooses, not the result for a given choice).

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

/-- the creatures needing a sector now -/
def needing (g : Game) : List Nat :=
  (g.objs.filter fun o => onBf o && o.p.isCreature && (sectorOf g o.p.id).isNone).map (·.p.id)

/-- 702.158c: give each of them the chosen sector (all read from the state before) -/
def assign (sc : GO → Bool) (ch : Nat → Nat) (g : Game) : Game :=
  if sculptorOn sc g then
    { g with ext := fun t => if t = secTag then g.ext t ++ (needing g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)]) else g.ext t }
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
    Ext.get (assign sc ch g) secTag = Ext.get g secTag ++ (needing g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)]) := by
  simp [assign, h, Ext.get]

/-- THEOREM (702.158c): every creature that needed a sector has one afterwards -/
theorem assign_all (sc ch) (g : Game) (h : sculptorOn sc g = true) (i : Nat) (hi : i ∈ needing g) :
    (sectorOf (assign sc ch g) i).isSome = true := by
  unfold sectorOf; rw [rows_assign sc ch g h]
  have hm : [(i : Int), ((ch i % 3 : Nat) : Int)] ∈ (Ext.get g secTag ++ (needing g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)])).filter
      (fun r => r.head? == some (i : Int)) := by
    simp only [List.mem_filter, List.mem_append, List.mem_map]; exact ⟨.inr ⟨i, hi, rfl⟩, by simp⟩
  cases hl : ((Ext.get g secTag ++ (needing g).map (fun (i : Nat) => [(i : Int), ((ch i % 3 : Nat) : Int)])).filter
      (fun r => r.head? == some (i : Int))).getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hl; rw [hl] at hm; cases hm
  | some r => rfl

/-- THEOREM (702.158b): only creatures on the battlefield (permanents) are given one -/
theorem assign_only_bf (g : Game) (i : Nat) (hi : i ∈ needing g) : ∃ o ∈ g.objs, o.p.id = i ∧ onBf o = true := by
  simp only [needing, List.mem_map, List.mem_filter, Bool.and_eq_true] at hi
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

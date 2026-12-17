import CR.Game
import CR.Window

/-! Sector designation data and the ordered state update. -/
namespace CR.KwSector
open CR.Gm

def secTag : Nat := 4

/-- the sector of permanent i (latest record) -/
def sectorOf (g : Game) (i : Nat) : Option Nat :=
  ((g.ext secTag).filter fun r => r.head? == some (i : Int)).getLast?.map fun r => (r.getD 1 0).toNat

def sculptorOn (sc : GO → Bool) (g : Game) : Bool := g.objs.any fun o => onBf o && sc o

def needsSector (g : Game) (o : GO) : Bool :=
  onBf o && o.p.isCreature && (sectorOf g o.p.id).isNone

/-- The creatures needing a sector now. -/
def needing (g : Game) : List Nat :=
  (g.objs.filter (needsSector g)).map (·.p.id)

def controlsSculptor (sc : GO → Bool) (g : Game) (player : Nat) : Bool :=
  g.objs.any fun o => onBf o && ctlLive g o == player && sc o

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
    (fun a b => decide (sectorChoiceRank sc g (ctlLive g a) ≤ sectorChoiceRank sc g (ctlLive g b)))

def sectorChoiceOrder (sc : GO → Bool) (g : Game) : List Nat :=
  (sectorChoiceCards sc g).map (·.p.id)

theorem sectorChoiceOrder_perm (sc : GO → Bool) (g : Game) :
    (sectorChoiceOrder sc g).Perm (needing g) :=
  (List.mergeSort_perm _ _).map _

theorem sectorChoiceCards_ordered (sc : GO → Bool) (g : Game) :
    (sectorChoiceCards sc g).Pairwise
      (fun a b => sectorChoiceRank sc g (ctlLive g a) ≤ sectorChoiceRank sc g (ctlLive g b)) := by
  let key := fun (o : GO) => sectorChoiceRank sc g (ctlLive g o)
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

/-- Clear sectors on a board without a sculptor. The priority pass first checks the stack. -/
def clear (sc : GO → Bool) (g : Game) : Game :=
  if sculptorOn sc g then g else { g with ext := fun t => if t = secTag then [] else g.ext t }

/-- The printed parameterized keyword for space sculptor. -/
def kwSpaceSculptor : Nat := 270

def spaceSculptor (g : Game) (o : GO) : Bool :=
  !downNow g o.p.id && (kwP6 g o).any (·.1 == kwSpaceSculptor)

def sectorPickKey (id : Nat) : Nat := 2 ^ 52 + id

/-- Record the controller's sector choice for each unassigned creature.
A stack ability can retain designations after the last sculptor leaves,
but cannot assign sectors to new creatures. -/
def refreshSectors (g : Game) (retain : Bool) : Game :=
  if sculptorOn (spaceSculptor g) g then
    assign (spaceSculptor g) (fun card =>
      ((objById g card).map fun o => g.picks (ctlLive g o, sectorPickKey card)).getD 0) g
  else if retain then g
  else clear (spaceSculptor g) g

theorem refreshSectors_other (g : Game) (retain : Bool) (tag : Nat) (other : tag ≠ secTag) :
    (refreshSectors g retain).ext tag = g.ext tag := by
  by_cases active : sculptorOn (spaceSculptor g) g = true
  · simp [refreshSectors, assign, active, other]
  · cases retain <;> simp [refreshSectors, clear, active, other]

end CR.KwSector

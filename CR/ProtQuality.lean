/-!
# GAP 145 (702.16a): protection quality = predicate on the SOURCE's current characteristics,
in whatever zone the source is (spell on stack by its type, permanent by current type); a card
name only hits when the quality is stated as a name.
# GAP 146 (702.16b-e): DEBT = one predicate, four consumers: Damage prevented, Enchanted/Equipped
(attach), Blocked, Targeted. "from everything"/"from a player" only change the predicate.
# GAP 147 (702.16n/p): "doesn't remove X" = per-instance exempt set; Benevolent Blessing-style
exemptions freeze the attached set when the effect starts.
-/
namespace CR.ProtQuality

structure Src where
  id : Nat
  ctrl : Nat
  types : List String       -- current characteristics in its current zone
  colors : List String
  name : String

inductive Q | type (t : String) | color (c : String) | named (n : String) | player (p : Nat) | everything

def hits (s : Src) : Q → Bool
  | .type t => s.types.contains t
  | .color c => s.colors.contains c
  | .named n => s.name == n
  | .player p => s.ctrl == p
  | .everything => true

/-- the single DEBT predicate -/
def shields (qs : List Q) (s : Src) : Bool := qs.any (hits s)

def canTarget (qs : List Q) (s : Src) : Bool := !shields qs s
def canBlock  (qs : List Q) (blocker : Src) : Bool := !shields qs blocker
def dmgAfter  (qs : List Q) (s : Src) (n : Nat) : Nat := if shields qs s then 0 else n
/-- attachment stays unless shielded AND not in this instance's exempt set (snapshot ids) -/
def attachStays (qs : List Q) (exempt : List Nat) (a : Src) : Bool := !shields qs a || exempt.contains a.id

/-- general: all four consumers agree, they read only `shields` -/
theorem debt_uniform (qs : List Q) (s : Src) (n : Nat) (h : shields qs s = true) :
    canTarget qs s = false ∧ canBlock qs s = false ∧ dmgAfter qs s n = 0 ∧ attachStays qs [] s = false := by
  simp [canTarget, canBlock, dmgAfter, attachStays, h]

theorem no_prot_noop (qs : List Q) (s : Src) (n) (h : shields qs s = false) :
    canTarget qs s = true ∧ dmgAfter qs s n = n ∧ attachStays qs [] s = true := by
  simp [canTarget, dmgAfter, attachStays, h]

/-- 702.16p: exempt (snapshotted) attachments stay even when shielded -/
theorem exempt_stays (qs ex) (a : Src) (h : ex.contains a.id = true) : attachStays qs ex a = true := by
  simp_all [attachStays]

/-- 145: a name-quality never hits by type, a type-quality never by name -/
example : hits ⟨1, 0, ["Instant"], [], "Lightning Bolt"⟩ (.type "Lightning Bolt") = false := rfl
example : hits ⟨1, 0, ["Instant"], [], "Lightning Bolt"⟩ (.named "Lightning Bolt") = true := rfl

end CR.ProtQuality

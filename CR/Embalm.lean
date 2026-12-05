/-!
# 702.128 embalm / 702.129 eternalize: exile this card from your graveyard (cost, sorcery speed):
create a token copy with exceptions (707.9b: exceptions become part of the copiable values)
* embalm: white, no mana cost, Zombie added
* eternalize: black, 4/4, no mana cost, Zombie added
-/
namespace CR.Emb

structure CV where
  color : Nat
  cost : Option Nat
  pt : Option (Int × Int)
  types : List Nat

def zombie : Nat := 1
def white : Nat := 1
def black : Nat := 2

def addZ (ts : List Nat) : List Nat := if ts.contains zombie then ts else zombie :: ts

def embalm (c : CV) : CV := { c with color := white, cost := none, types := addZ c.types }
def eternalize (c : CV) : CV := { c with color := black, cost := none, pt := some (4, 4), types := addZ c.types }

/-- 707.9b: a copy of the token copies the exceptions too (they're copiable values) -/
theorem copy_of_embalmed (c : CV) : embalm (embalm c) = embalm c := by
  simp [embalm, addZ]; split <;> simp_all [List.contains]
theorem eternal_idem (c : CV) : eternalize (eternalize c) = eternalize c := by
  simp [eternalize, addZ]; split <;> simp_all [List.contains]

theorem eternal_pt (c : CV) : (eternalize c).pt = some (4, 4) := rfl
theorem zombie_added (c : CV) : (embalm c).types.contains zombie = true := by
  simp [embalm, addZ]; split <;> simp_all
end CR.Emb

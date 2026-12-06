/-!
# 702.151 reconfigure (+ 702.92 living weapon)
* reconfigure attach: to ANOTHER target creature you control (sorcery speed); while attached it
  isn't a creature (151b); unattach: only if attached
* living weapon: when it enters, create a 0/0 black Phyrexian Germ token and attach this to it
-/
namespace CR.Rec

structure E where
  self : Nat
  attached : Option Nat := none

def isCreature (e : E) : Bool := e.attached.isNone

def attach (e : E) (t : Nat) (yours : List Nat) : E :=
  if t != e.self && yours.contains t then { e with attached := some t } else e
def unattach (e : E) : E := { e with attached := none }

theorem attached_not_creature (e : E) (t : Nat) (y : List Nat) (h1 : t ≠ e.self) (h2 : y.contains t = true) :
    isCreature (attach e t y) = false := by
  have : t ∈ y := by simpa using h2
  simp [attach, isCreature, h1, this]
theorem not_to_self (e : E) (y : List Nat) : attach e e.self y = e := by simp [attach]
theorem unattach_creature (e : E) : isCreature (unattach e) = true := rfl
end CR.Rec

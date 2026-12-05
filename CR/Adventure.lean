/-!
# 716 adventurer cards
* 716.3d an Adventure spell that resolves is exiled (not graveyard); while it stays exiled its
  controller may play it, but NOT as an Adventure
* countered / fizzled Adventure: goes to the graveyard normally (only resolution exiles)
* 716.4 outside the stack it has only its normal characteristics
-/
namespace CR.Adv

inductive Z where | hand | stack | gy | exile | bf
deriving DecidableEq

structure C where
  zone : Z
  asAdv : Bool := false      -- on the stack as an Adventure
  advExiled : Bool := false  -- exiled by 716.3d (permission)

def resolveTo (c : C) (permanent : Bool) : C :=
  if c.asAdv then { zone := .exile, advExiled := true }
  else { zone := if permanent then .bf else .gy }

def counter (_ : C) : C := { zone := .gy }

/-- may cast from exile, only not as an Adventure -/
def castFromExileOK (c : C) (asAdventure : Bool) : Bool := c.zone == .exile && c.advExiled && !asAdventure

theorem adv_exiled (c : C) (p : Bool) (h : c.asAdv = true) : (resolveTo c p).zone = .exile ∧ (resolveTo c p).advExiled = true := by
  simp [resolveTo, h]

theorem no_double_adventure (c : C) : castFromExileOK c true = false := by simp [castFromExileOK]

theorem countered_gy (c : C) : (counter c).zone = .gy ∧ (counter c).advExiled = false := ⟨rfl, rfl⟩

theorem then_creature (c : C) (h : c.asAdv = true) (p : Bool) : castFromExileOK (resolveTo c p) false = true := by
  simp [castFromExileOK, resolveTo, h]
end CR.Adv

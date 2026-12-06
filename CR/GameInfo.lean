import CR.Evasion
import CR.GameMove
/-!
# Evasion data read from the game's permanents (so keyword counters and granted keywords count)

Evasion.Info.hasK is built from each permanent's `has` (printed/granted keywords OR keyword
counters, 122.1b), mapping Evasion's keyword numbers (Ev.K.*) to the game's flags (SB.Flag.*).
-/
namespace CR.Gm
open CR

def evFlag (k : Nat) : Option Nat :=
  if k = Ev.K.flying then some SB.Flag.flying else if k = Ev.K.reach then some SB.Flag.reach
  else if k = Ev.K.shadow then some SB.Flag.shadow else if k = Ev.K.horse then some SB.Flag.horse
  else if k = Ev.K.fear then some SB.Flag.fear else if k = Ev.K.intim then some SB.Flag.intim
  else if k = Ev.K.skulk then some SB.Flag.skulk else if k = Ev.K.menace then some SB.Flag.menace
  else if k = Ev.K.unbl then some SB.Flag.unbl else none

def infoOf (g : Game) (col : Nat → Nat) (art : Nat → Bool) : Ev.Info where
  hasK i k := match findBf g i, evFlag k with | some o, some f => o.p.has f | _, _ => false
  col := col
  art := art
  power i := match findBf g i with | some o => (o.p.power : Int) | none => 0

/-- a permanent with flying (printed, granted, or from a counter) is a flyer for blocking -/
theorem flying_read (g : Game) (col art) (i : Nat) (o : GO) (hf : findBf g i = some o)
    (h : o.p.has SB.Flag.flying = true) : Ev.has (infoOf g col art) i Ev.K.flying = true := by
  simp only [Ev.has, infoOf, hf, evFlag, if_true]; exact h

/-- objects not on the battlefield have no evasion -/
theorem gone_no_evasion (g : Game) (col art) (i k : Nat) (hf : findBf g i = none) :
    Ev.has (infoOf g col art) i k = false := by
  simp [Ev.has, infoOf, hf]

end CR.Gm

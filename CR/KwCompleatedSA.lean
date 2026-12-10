import CR.GameValidP3
import CR.ExtStore
import CR.KwCompleatedLoop
/-!
# 107.4f / 601.2b Phyrexian payment choice as a special action (R45, GAPS 338) — a LEAF on FIn.sa / Rules.sa

The caster announces how many Phyrexian symbols of each colour they pay with 2 life by the generic
special action (`FIn.sa pl k` with `Rules.sa k = phyAct m`): it writes the row `[pl, w, u, b, r, g, c]`
under Game.ext tag 2, which castC reads (phyCh) and the cast consumes (phyG, R45).
Every loop invariant holds by the once-for-all proof of FIn.sa.

* phyAct_read: the row written is the one castC reads (phyCh = the chosen amounts)
* phyAct_only: nothing but the tag-2 record changes
-/
namespace CR.KwCompleatedSA
open CR CR.Gm CR.GameValid CR.Ext

/-- the choice row for player pl and life-paid amounts m -/
def phyRow (pl : Nat) (m : Mana) : List Int := [(pl : Int), m.w, m.u, m.b, m.r, m.g, m.c]

/-- the special action: choose m (offered whenever the loop lets the player act) -/
def phyAct (m : Mana) : SAct where
  ok := fun _ _ _ => true
  e := fun pl g => (put g phyTag (phyRow pl m)).ext

/-- THEOREM: the row written is the one castC reads -/
theorem phyAct_read (m : Mana) (pl : Nat) (g : Game) : phyCh ((phyAct m).run pl g) pl = m := by
  simp [phyCh, SAct.run, phyAct, put, phyRow, List.filter_append, List.getLast?_append, rowMana]

/-- THEOREM: no other state changes (objects, players, every other field and ext tag) -/
theorem phyAct_only (m : Mana) (pl : Nat) (g : Game) :
    (phyAct m).run pl g = { g with ext := fun t => if t = phyTag then g.ext t ++ [phyRow pl m] else g.ext t } := by
  simp [SAct.run, phyAct, put]

end CR.KwCompleatedSA

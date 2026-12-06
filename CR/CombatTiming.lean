import CR.CastGate
/-!
# 506.8: spells cast "only before [a point in the combat phase]"
"Cast only before blockers are declared" (Defensive Formation style) is a can't-cast
restriction that reads where the turn is. The points are the turn-based declarations at the
start of the attackers/blockers steps and the damage/end-of-combat steps (506.8a-e), so "before
point p" = an earlier step. As a CastGate restriction it beats flash permission (101.2).
-/
namespace CR.CombatTiming
open CR CR.Gm CR.GameValid CR.GameValidAll CR.CastGate

def Step.idx : Step → Nat
  | .untap => 0 | .upkeep => 1 | .draw => 2 | .main1 => 3 | .beginCombat => 4 | .attackers => 5
  | .blockers => 6 | .damage => 7 | .endCombat => 8 | .main2 => 9 | .endStep => 10 | .cleanup => 11

/-- 506.8: card nm may be cast only before point p (it is past p from p's step on) -/
def onlyBefore (nm : Nat) (p : Step) (P : CPerm := {}) : CPerm :=
  { P with cantCast := fun s pl n => P.cantCast s pl n || (n == nm && decide (Step.idx p ≤ Step.idx s.pos.step)) }

/-- THEOREM (506.8): at or after the point, casting the card does nothing, even with flash -/
theorem too_late (R : Rules) (nm : Nat) (p : Step) (P : CPerm) (ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat)
    (o : GO) (ho : findHand s.cc.c.ps.s.g pl i = some o) (hn : o.p.name = nm)
    (hl : Step.idx p ≤ Step.idx s.pos.step) :
    cstep R (onlyBefore nm p P) ctr cpy dest tgt legal X a s (.m (.cast pl i)) = s :=
  cant_beats_flash R _ ctr cpy dest tgt legal X a s pl i o ho (by simp [onlyBefore, hn, hl])

/-- before the point the restriction adds nothing -/
theorem in_time (nm : Nat) (p : Step) (P : CPerm) (s : FC) (pl n : Nat) (h : Step.idx s.pos.step < Step.idx p) :
    (onlyBefore nm p P).cantCast s pl n = P.cantCast s pl n := by
  simp only [onlyBefore]
  have : ¬ (Step.idx p ≤ Step.idx s.pos.step) := by omega
  simp [this]

end CR.CombatTiming

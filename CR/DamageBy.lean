import CR.GameEff
/-!
# 120.9 "the damage dealt" by specified sources, on the real Game's event log

`dealtBy S evs` = the damage the events record as dealt by sources in S (objects or players).
Damage events carry their source (DamageGame.source_named), so damage dealt at the same time by
other sources is never counted: running another source's instructions leaves the count alone.
-/
namespace CR.DamageBy
open CR CR.Gm

def dmgOf (S : Nat → Bool) : Event → Nat
  | .dmgObj s _ n => if S s then n else 0
  | .dmgPl s _ n _ => if S s then n else 0
  | _ => 0

def dealtBy (S : Nat → Bool) (evs : List Event) : Nat := (evs.map (dmgOf S)).sum

theorem dealtBy_append (S : Nat → Bool) (a b : List Event) :
    dealtBy S (a ++ b) = dealtBy S a + dealtBy S b := by
  simp [dealtBy]

private theorem counterLosses_not_damage (S : Nat → Bool) (g : Game) (t n : Nat) :
    (List.map (dmgOf S) (damageCounterLosses g t n)).sum = 0 := by
  unfold damageCounterLosses
  split
  · rfl
  · simp only [List.map_append, List.sum_append]
    rw [Nat.add_eq_zero_iff]
    constructor <;> split <;> (try split) <;> rfl

/-- 120.9: an instruction of a source outside S adds nothing to S's damage dealt -/
theorem prim_other (S : Nat → Bool) (src : Nat) (hS : S src = false) (g : Game) (p : Prim) :
    dealtBy S (prim src g p).evs = dealtBy S g.evs := by
  cases p <;> simp only [prim] <;> (try split) <;> (try split) <;> simp [dealtBy, damageObjectEvents, counterLosses_not_damage, dmgOf, hS, setLife, onObj, specialCounterPlacement, namedCounterPlacement, namedCounterRemoval, counterPlacementEvent]

theorem runPrims_other (S : Nat → Bool) (src : Nat) (hS : S src = false) :
    ∀ (ps : List Prim) (g : Game), dealtBy S (runPrims src g ps).evs = dealtBy S g.evs
  | [], _ => rfl
  | p :: ps, g => by
    show dealtBy S (runPrims src (prim src g p) ps).evs = _
    rw [runPrims_other S src hS ps, prim_other S src hS]

/-- 120.9 + 120.3e: damage from a source in S to a creature, battle or planeswalker (120.1a) is counted in full (122.1c: when no shield counter prevents it) -/
theorem prim_self_obj (S : Nat → Bool) (src : Nat) (hS : S src = true) (g : Game) (t n : Nat)
    (hp : dmgAt g t = true) (hsh : shieldedAt g t = false) :
    dealtBy S (prim src g (.dmg t n)).evs = dealtBy S g.evs + n := by
  by_cases hn : n = 0
  · subst hn; simp [prim]
  · simp [prim, hn, hp, hsh, dealtBy, damageObjectEvents, counterLosses_not_damage, dmgOf, hS]

/-- ... and to a player -/
theorem prim_self_pl (S : Nat → Bool) (src : Nat) (hS : S src = true) (g : Game) (pl n : Nat) (c : Bool) (hl : liveP g pl = true) :
    dealtBy S (prim src g (.dmgPl pl n c)).evs = dealtBy S g.evs + n := by
  by_cases hn : n = 0
  · subst hn; simp [prim]
  · simp [prim, hn, hl, dealtBy, dmgOf, hS, setLife]

/-- 120.9 headline: two sources deal damage at the same time (one after the other in the same
event batch); "the damage dealt" by the specified source counts only its own instructions -/
theorem simultaneous_only_specified (S : Nat → Bool) (a b : Nat) (ha : S a = true) (hb : S b = false)
    (g : Game) (pa pb : List Prim) :
    dealtBy S (runPrims b (runPrims a g pa) pb).evs = dealtBy S (runPrims a g pa).evs :=
  runPrims_other S b hb pb _

end CR.DamageBy

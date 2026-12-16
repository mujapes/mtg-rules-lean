import CR.DmgLoop
/-!
# 120.3g / 702.164 toxic in the game loop (R17, GAPS 306: toxic's source field)

The source field is the parameterised keyword list `Perm.kwp` (702.1c, GAPS 137): toxic N is an
entry (DmgLoop.toxBit, N). The loop's combat damage step (GameValidStackP7.damageStepR, through
DmgLoop.primRD/primD) reads the source's characteristics once (510.2) and, for COMBAT damage to a
player, gives that player toxOf sp more poison counters (toxG), in addition to the damage's other
results (life loss or, with infect, poison; lifelink).
-/
namespace CR.ToxicLoop
open CR CR.Gm

/-- 702.164b: total toxic value is the sum over the toxic instances -/
theorem toxOf_cons (sp : SB.Perm) (N : Nat) :
    toxOf { sp with kwp := (toxBit, N) :: sp.kwp } = N + toxOf sp := by
  simp [toxOf]

/-- other parameterised keywords add nothing to the toxic value -/
theorem toxOf_cons_other (sp : SB.Perm) (k N : Nat) (hk : k ≠ toxBit) :
    toxOf { sp with kwp := (k, N) :: sp.kwp } = toxOf sp := by
  simp [toxOf, hk]

/-- 120.3g: toxic applies only to combat damage: noncombat damage to a player gives no toxic poison -/
theorem toxG_noncombat (sp : SB.Perm) (pl : Nat) (g : Game) : toxG sp pl false g = g := by
  simp [toxG]

/-- a source without toxic gives none -/
theorem toxG_none (sp : SB.Perm) (pl : Nat) (cmb : Bool) (g : Game) (h : toxOf sp = 0) : toxG sp pl cmb g = g := by
  simp [toxG, h]

/-- 120.3g/702.164c: combat damage n > 0 to player pl from a source with toxic and no infect or
lifelink: the 120.3a life-loss result if allowed, then the total toxic value in poison counters -/
theorem toxic_combat (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat)
    (hi : sp.has Flag.infect = false) (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0) (hv : liveP g pl = true) :
    primD sp src g (.dmgPl pl n true) =
      toxG sp pl true (damagePlayer src g pl n true) := by
  simp only [SB.Perm.has] at hi hl; simp [primD, hn, hi, hl, hv]

/-- the toxic step itself: exactly toxOf sp poison counters for pl and a fresh timestamp -/
theorem toxG_poison (sp : SB.Perm) (pl : Nat) (g : Game) (h : 0 < toxOf sp)
    (allowed : ReplGame.costProhibited g (.prim sp.id (.poison pl (toxOf sp))) = false) :
    toxG sp pl true g = stampSpecialCounter
      { g with pls := g.pls.modify pl (fun q => { q with poison := q.poison + toxOf sp }) } pl .poison := by
  simp [toxG, h, allowed]

theorem toxG_prohibited (sp : SB.Perm) (pl : Nat) (g : Game)
    (blocked : ReplGame.costProhibited g (.prim sp.id (.poison pl (toxOf sp))) = true) :
    (toxG sp pl true g).pls = g.pls ∧ (toxG sp pl true g).fresh = g.fresh := by
  by_cases amount : 0 < toxOf sp
  · simp only [toxG, amount, blocked, decide_true, Bool.true_and, ite_true, ReplGame.wbG]
    split <;> exact ⟨rfl, rfl⟩
  · simp [toxG, amount]

private def protectedToxicPool : Game :=
  let player : SB.Pl := { life := 15, poison := 0, drewEmpty := false, lost := false }
  { objs := [], pls := List.replicate 4 player
    team := some (fun seat => seat / 2), tshare := true
    ext := fun tag => if tag = ReplGame.rTag then
      [[-1, 0, 20, 0, -1, -1, 11, 0, 0, -1, 0]] else [] }

example :
    let source : SB.Perm :=
      { id := 4, ctrl := 3, tough := 2, damage := 0, dt := false, legend := false,
        name := 4, kwp := [(toxBit, 2)] }
    let g := primD source 4 protectedToxicPool (.dmgPl 1 3 true)
    (poisonV g 1, (g.pls[1]?).map (·.life), g.evs.contains (.dmgPl 4 1 3 true)) =
      (0, some 12, true) := by decide

example :
    let source : SB.Perm :=
      { id := 4, ctrl := 3, tough := 2, damage := 0, dt := false, legend := false,
        name := 4, kwp := [(toxBit, 2)], kw := 2 ^ SB.Flag.infect }
    let first := primD source 4 protectedToxicPool (.dmgPl 1 3 true)
    let second := primD source 4 first (.dmgPl 3 3 true)
    (poisonV second 1, poisonV second 3, (second.pls[1]?).map (·.life),
      second.evs.contains (.dmgPl 4 1 3 true)) =
      (0, 5, some 15, true) := by decide

/-- 702.164c + 702.90b: toxic and infect together: both give poison (n from infect, then the toxic value) -/
theorem toxic_infect (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat)
    (hi : sp.has Flag.infect = true) (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0) (hv : liveP g pl = true) :
    primD sp src g (.dmgPl pl n true) =
      toxG sp pl true (infectDamagePlayer src g pl n true) := by
  simp only [SB.Perm.has] at hi hl; simp [primD, hn, hi, hl, hv]

/-- the toxic step preserves object identities and advances the clock monotonically -/
theorem toxG_frame (sp : SB.Perm) (pl : Nat) (cmb : Bool) (g : Game) : DKeeps g (toxG sp pl cmb g) := toxG_dkeeps sp pl cmb g

end CR.ToxicLoop

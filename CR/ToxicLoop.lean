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

/-- the toxic step itself: exactly toxOf sp poison counters for pl, nothing else changes -/
theorem toxG_poison (sp : SB.Perm) (pl : Nat) (g : Game) (h : 0 < toxOf sp) :
    toxG sp pl true g = { g with pls := g.pls.modify pl (fun q => { q with poison := q.poison + toxOf sp }) } := by
  simp [toxG, h]

/-- 702.164c + 702.90b: toxic and infect together: both give poison (n from infect, then the toxic value) -/
theorem toxic_infect (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat)
    (hi : sp.has Flag.infect = true) (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0) (hv : liveP g pl = true) :
    primD sp src g (.dmgPl pl n true) =
      toxG sp pl true { g with pls := cdmPls g src pl n true (g.pls.modify pl (fun q => { q with poison := q.poison + n })), evs := g.evs ++ [.dmgPl src pl n true] } := by
  simp only [SB.Perm.has] at hi hl; simp [primD, hn, hi, hl, hv]

/-- the toxic step never changes objects, ids, fresh or the outside lists (DKeeps) -/
theorem toxG_frame (sp : SB.Perm) (pl : Nat) (cmb : Bool) (g : Game) : DKeeps g (toxG sp pl cmb g) := toxG_dkeeps sp pl cmb g

end CR.ToxicLoop

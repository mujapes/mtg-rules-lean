import CR.CtrKinds
import CR.GameStatic
import CR.GameValidP3
import CR.UNowPT
/-!
# 702.87 level up as an activated ability of the loop (R18, GAPS 306 R17 leftover)

702.87a: "Level up [cost]" means "[Cost]: Put a level counter on this permanent. Activate only as a
sorcery." `withLevelUp R nm c` is a rules entry: cards named nm get one more activated ability
(`luAb c`: mana cost c, sorcery timing, no {T}) at index k0 = (R.ab nm).length, and the effect table
answers its stack key (src, 2*k0+1) with the loop primitive `Prim.ctr src SB.CK.level 1` (711 level
counters, CtrKinds) when the source is a permanent named nm. The effect reads the source's name as it
resolves (EffI.look), so another card whose k0-th ability shares the key keeps its own effect.
Residual: if the source is no longer on the battlefield when the ability resolves its name cannot be
read and the entry falls back to R.eff (for a level-up source that entry would put a counter on an
object that is gone, i.e. nothing, 608.2b; but R.eff at that key is the caller's).
-/
namespace CR.LevelUp
open CR CR.Gm CR.GameValid CR.CtrKinds

/-- 702.87a: the ability: cost c, activate only as a sorcery -/
def luAb (c : Cost) : Ab := { mana := c, sorc := true }

/-- name code of the battlefield permanent s (0 = none, else name + 1) -/
def nameCode (g : Game) (s : Nat) : Nat :=
  ((g.objs.find? fun o => o.p.id == s && o.zone == .battlefield).map (·.p.name + 1)).getD 0

/-- the effect table with the level-up entry for cards named nm (ability index k0) -/
def luEff (nm k0 : Nat) (eff : (Nat × Nat) → EffI) (x : Nat × Nat) : EffI :=
  if x.2 = 2 * k0 + 1 then
    .look (fun g => nameCode g x.1) (fun cd => if cd = nm + 1 then .prims x.1 [.ctr x.1 SB.CK.level 1] else eff x)
  else eff x

/-- the rules entry: cards named nm have level up c -/
def withLevelUp (R : Rules) (nm : Nat) (c : Cost) : Rules :=
  { R with ab := fun n => if n = nm then R.ab n ++ [luAb c] else R.ab n,
           eff := luEff nm (R.ab nm).length R.eff }

theorem luAb_sorc (c : Cost) : (luAb c).sorc = true ∧ (luAb c).tapC = false ∧ (luAb c).mana = c := ⟨rfl, rfl, rfl⟩

/-- the card gets exactly one more activated ability, the level up one, after its others -/
theorem ab_named (R : Rules) (nm : Nat) (c : Cost) : (withLevelUp R nm c).ab nm = R.ab nm ++ [luAb c] := by
  simp [withLevelUp]

theorem ab_index (R : Rules) (nm : Nat) (c : Cost) : ((withLevelUp R nm c).ab nm)[(R.ab nm).length]? = some (luAb c) := by
  simp [ab_named]

/-- other cards are untouched -/
theorem ab_other (R : Rules) (nm n : Nat) (c : Cost) (h : n ≠ nm) : (withLevelUp R nm c).ab n = R.ab n := by
  simp [withLevelUp, h]

theorem eff_other_key (R : Rules) (nm : Nat) (c : Cost) (x : Nat × Nat) (h : x.2 ≠ 2 * (R.ab nm).length + 1) :
    (withLevelUp R nm c).eff x = R.eff x := by
  simp [withLevelUp, luEff, h]

/-- 702.87a: the ability resolves with its source on the battlefield: one level counter on the source -/
theorem resolves (R : Rules) (nm : Nat) (c : Cost) (g : Game) (s : Nat) (h : nameCode g s = nm + 1) :
    ((withLevelUp R nm c).eff (s, 2 * (R.ab nm).length + 1)).run g = prim s g (.ctr s SB.CK.level 1) := by
  simp [withLevelUp, luEff, EffI.run, h, runPrims]

/-- a source with another name (another card's ability at the same index) keeps its own effect -/
theorem resolves_other (R : Rules) (nm : Nat) (c : Cost) (g : Game) (s : Nat) (h : nameCode g s ≠ nm + 1) :
    ((withLevelUp R nm c).eff (s, 2 * (R.ab nm).length + 1)).run g = (R.eff (s, 2 * (R.ab nm).length + 1)).run g := by
  simp [withLevelUp, luEff, EffI.run, h]

/-- nameCode ≠ 0 means the source is on the battlefield -/
theorem nameCode_present (g : Game) (s : Nat) (h : nameCode g s ≠ 0) : present g s = true := by
  unfold nameCode at h
  cases hf : g.objs.find? (fun o => o.p.id == s && o.zone == .battlefield) with
  | none => rw [hf] at h; simp at h
  | some o =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [present, List.any_eq_true]
    exact ⟨o, hm, hp⟩

/-- 702.87a + 711: resolving puts exactly one level counter on it (levelC + 1 on the source's Perm),
with the updated counter count recorded and a new timestamp for the kind -/
theorem resolves_level (R : Rules) (nm : Nat) (c : Cost) (g : Game) (s : Nat) (h : nameCode g s = nm + 1) :
    ((withLevelUp R nm c).eff (s, 2 * (R.ab nm).length + 1)).run g =
      stampCounterKind
        { onObj g s (fun o => { o with p := addC SB.CK.level 1 o.p }) with evs := g.evs ++ [.ctr s 1, namedCounterPlacement g s SB.CK.level 1] }
        s SB.CK.level := by
  have presentSource := nameCode_present g s (show nameCode g s ≠ 0 by rw [h]; omega)
  exact (resolves R nm c g s h).trans
    (prim_ctr s g s SB.CK.level 1 (by decide) presentSource)

/-- 702.87a "activate only as a sorcery": the ability's timing check is the sorcery one (Casting.mayCast) -/
theorem timing (c : Cost) (m own empty : Bool) : mayCast (luAb c).sorc m own empty = (m && own && empty) := by
  simp [luAb, mayCast]

/-- 107.8 / 711.2: a level band sets base P/T in layer 7b while
the source has the corresponding number of level counters. -/
def levelBandPT (low : Nat) (high : Option Nat) (pt : Int × Int) : Sab :=
  fun _ source => if band low high source.p then [(source.p.id, .ptSet, fun _ => pt)] else []

theorem levelBandPT_closed (g : Game) (o : GO) (low high : Nat) (pt : Int × Int) :
    levelBandPT low (some high) pt g o =
      if low ≤ levelC o.p ∧ levelC o.p ≤ high then [(o.p.id, .ptSet, fun _ => pt)] else [] := by
  simp [levelBandPT, band]

theorem levelBandPT_open (g : Game) (o : GO) (low : Nat) (pt : Int × Int) :
    levelBandPT low none pt g o =
      if low ≤ levelC o.p then [(o.p.id, .ptSet, fun _ => pt)] else [] := by
  simp [levelBandPT, band]

/-- A level band for the canonical layer pass. Its current range is
checked against counters on the battlefield source each time it is read. -/
def levelBandAbility (low : Nat) (high : Option Nat) (power toughness : Int) : UNowPT.PAb :=
  { sub := .ptSet, self := true, other := false, sel := fun _ _ => true,
    op := .set (.k power) (.k toughness), levelBand := some (low, high) }

theorem levelBandAbility_live (g : Game) (source low : Nat) (high : Option Nat)
    (power toughness : Int) (o : GO)
    (found : g.objs.find? (fun o => o.p.id == source && onBf o) = some o) :
    UNowPT.levelBandOn g source (levelBandAbility low high power toughness).levelBand = band low high o.p := by
  simp [UNowPT.levelBandOn, levelBandAbility, found]

/-- Configure the ability-table entry printed in this level band. -/
def levelBandGrant (leveler low : Nat) (high : Option Nat) (template index : Nat) : List Int :=
  [(leveler : Int), (low : Int), (high.map Int.ofNat).getD (-1), (template : Int), (index : Int)]

theorem levelBandGrant_below (g : Game) (o : GO) (leveler low : Nat)
    (high : Option Nat) (template index : Nat) (below : levelC o.p < low) :
    UNow.levelAbilityLine g o (levelBandGrant leveler low high template index) = none := by
  have insufficient : ¬ ((low : Int) ≤ (o.p.ctrs.count SB.CK.level : Int)) := by
    change ¬ ((low : Int) ≤ (levelC o.p : Int))
    omega
  simp [UNow.levelAbilityLine, levelBandGrant, insufficient]

end CR.LevelUp

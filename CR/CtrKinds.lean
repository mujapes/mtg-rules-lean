import CR.GameEff
/-!
# 122.1 counters of kinds without a field, on the real Game (R17, GAPS 306 (c) + 711 level counters)

R17 hub edit: the loop primitive `Prim.ctr t k n` (GameEff.prim) puts n counters of kind k on
permanent t as entries of `Perm.ctrs` (`addC`). Kinds: SB.CK.stun/shield/finality (R11),
SB.CK.level (711, 702.87 level up), keyword counters SB.CK.kw b = kwBase + b (122.1b) for the
keyword with flag bit b. A keyword counter also sets bit b of `Perm.kwc`, the bit set the layer-6
keyword reading uses, so the permanent has the keyword (122.1b) while the COUNT is kept in ctrs
(two flying counters = two counters, one keyword, 702.1? redundancy rules apply to the ability).
-/
namespace CR.CtrKinds
open CR CR.Gm

/-- how many counters of kind k the permanent has (kinds kept in Perm.ctrs) -/
def count (p : SB.Perm) (k : Nat) : Nat := p.ctrs.count k

/-- 122.1: putting n counters of kind k adds exactly n of that kind -/
theorem addC_count (k n : Nat) (p : SB.Perm) : count (addC k n p) k = count p k + n := by
  simp [count, addC, List.count_append, List.count_replicate_self]

/-- and leaves every other kind alone -/
theorem addC_count_other (k j n : Nat) (p : SB.Perm) (h : j ≠ k) : count (addC k n p) j = count p j := by
  simp [count, addC, List.count_append, List.count_replicate, Ne.symm h]

/-- 122.1b: a keyword counter gives its keyword: bit b of the keyword-counter set is on -/
theorem addC_kw (b n : Nat) (p : SB.Perm) : (addC (SB.CK.kw b) n p).kwc.testBit b = true := by
  simp [addC, SB.CK.kw, SB.CK.kwBase, Nat.testBit_or, Nat.testBit_two_pow_self]

/-- a counter that is not a keyword counter changes no keyword -/
theorem addC_nokw (k n : Nat) (p : SB.Perm) (h : k < SB.CK.kwBase) : (addC k n p).kwc = p.kwc := by
  simp [addC]; omega

/-- 122.1b: keyword counters are counted: two of them are two counters (not one bit) -/
theorem kw_counted (b m n : Nat) (p : SB.Perm) :
    count (addC (SB.CK.kw b) n (addC (SB.CK.kw b) m p)) (SB.CK.kw b) = count p (SB.CK.kw b) + m + n := by
  rw [addC_count, addC_count]

/-- the kinds are distinct: level, shield, stun, finality and every keyword counter -/
theorem kinds_distinct (b : Nat) :
    SB.CK.level ≠ SB.CK.stun ∧ SB.CK.level ≠ SB.CK.shield ∧ SB.CK.level ≠ SB.CK.finality ∧
    SB.CK.kw b ≠ SB.CK.level ∧ SB.CK.kw b ≠ SB.CK.shield ∧ SB.CK.kw b ≠ SB.CK.stun ∧ SB.CK.kw b ≠ SB.CK.finality := by
  simp [SB.CK.level, SB.CK.stun, SB.CK.shield, SB.CK.finality, SB.CK.kw, SB.CK.kwBase]; omega

/-! ## 711 leveler cards: level counters -/

/-- the number of level counters -/
def levelC (p : SB.Perm) : Nat := count p SB.CK.level

/-- 711.2a/b: the striation "LEVEL lo-hi" (hi = none: "lo+") applies -/
def band (lo : Nat) (hi : Option Nat) (p : SB.Perm) : Bool := decide (lo ≤ levelC p) && hi.all (levelC p ≤ ·)

/-- 702.87a level up resolves: one more level counter -/
theorem levelUp (p : SB.Perm) : levelC (addC SB.CK.level 1 p) = levelC p + 1 := addC_count _ _ _

/-- 711.2b: an "N+" striation, once reached, stays on as level counters are added -/
theorem band_open_mono (lo n : Nat) (p : SB.Perm) (h : band lo none p = true) : band lo none (addC SB.CK.level n p) = true :=
by
  unfold band levelC at *
  rw [addC_count]
  simp at *
  omega

/-- 711.5: below the first striation's low end none of the striations with lo > 0 applies -/
theorem band_below (lo : Nat) (hi : Option Nat) (p : SB.Perm) (h : levelC p < lo) : band lo hi p = false := by
  simp [band]; omega

/-- 400.7/122.2: a permanent that changes zones comes back with no counters of these kinds -/
theorem reborn_count (p : SB.Perm) (k : Nat) : count p.reborn k = 0 := by
  simp [count, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

/-! ## On the game: the loop primitive -/

/-- A nonzero placement on a present permanent adds counters, records their event, and stamps the kind. -/
theorem prim_ctr (src : Nat) (g : Game) (t k n : Nat) (hn : n ≠ 0) (hp : present g t = true) :
    prim src g (.ctr t k n) = stampCounterKind
      { onObj g t (fun o => { o with p := addC k n o.p }) with evs := g.evs ++ [.ctr t n, namedCounterPlacement g t k n] } t k := by
  simp [prim, hn, hp]

theorem prim_ctr_gone (src : Nat) (g : Game) (t k n : Nat) (hp : present g t = false) :
    prim src g (.ctr t k n) = g := by simp [prim, hp]

/-- A tracked keyword counter is an ordinary timestamped grant in the live ability layer. -/
theorem counter_in_ability_layer (g : Game) (o : GO) (b stamp : Nat)
    (present : SB.CK.kw b ∈ o.p.ctrs)
    (recorded : recordedCounterStamp g o.p.id (SB.CK.kw b) = some stamp) :
    kwN ⟨.ability, stamp, 0, 0, fun flags => flags ||| 2 ^ b⟩ ∈ kwEffsOf g o := by
  apply List.mem_map_of_mem
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_filterMap.mpr
  refine ⟨SB.CK.kw b, List.mem_eraseDups.mpr present, ?_⟩
  simp only [SB.CK.kw] at recorded ⊢
  simp [recorded]

end CR.CtrKinds

import CR.KwInstances
import CR.CastSacCost
import CR.CardTypesP3
import CR.FaceDownLoop
/-!
# R101c3: own theorems for restated rows (pool C, third import set)
-/
namespace CR.SplitR101c3
open CR CR.Gm CR.GameValid

/-- 702.16m: a duplicate protection-from-the-same-quality instance changes nothing -/
theorem protection_redundant (g : Game) (o : GO) (s : SB.Perm) (e : Nat × Nat) (l : List (Nat × Nat))
    (hk : kwP6 g o = e :: l) (he : e ∈ l) :
    protFrom g o s = l.any (fun v => v.1 == SB.Flag.protection && Qual.hits g v.2 s) := by
  unfold protFrom; rw [hk]; exact KwInstances.param_redundant l e he _

/-- 702.14e: a duplicate landwalk instance of the same kind changes nothing -/
theorem landwalk_redundant (g : Game) (o : GO) (dp : Nat) (e : Nat × Nat) (l : List (Nat × Nat))
    (hk : kwP6 g o = e :: l) (he : e ∈ l) :
    walksVs g o dp = l.any (fun v => v.1 == SB.Flag.landwalk &&
      g.objs.any fun x => x.zone == .battlefield && x.p.ctrl == dp && x.p.hasType SB.CT.land && Qual.hits g v.2 x.p) := by
  unfold walksVs; rw [hk]; exact KwInstances.param_redundant l e he _

/-- 702.166a: bargain: no sacrifice, or exactly one artifact, enchantment or token you control -/
theorem bargain_sacrifice (g : Game) (pl : Nat) (ids : List Nat) (h : CastSacCost.bargainOK g pl ids = true) :
    ids = [] ∨ ∃ i o, ids = [i] ∧ findBf g i = some o ∧ o.p.ctrl = pl ∧
      (o.p.hasType SB.CT.artifact = true ∨ o.p.hasType SB.CT.enchantment = true ∨ CovW1b_K14.mergedPermanentIsToken g o = true) := by
  match ids, h with
  | [], _ => exact Or.inl rfl
  | [i], h =>
    right
    simp only [CastSacCost.bargainOK, Option.any_eq_true] at h
    obtain ⟨o, ho, hc⟩ := h
    refine ⟨i, o, rfl, ho, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1, or_assoc.mp hc.2⟩
  | _ :: _ :: _, h => simp [CastSacCost.bargainOK] at h

/-- 702.5a: an "enchant ... you control" Aura can't legally enchant another player's permanent -/
theorem enchant_you_control (m c : Nat) (h : SB.Perm) (hm : m < 1024) (hc : h.ctrl ≠ c) :
    SB.hostOK (SB.enchR m true) c h = false := by
  rw [CardTypes.enchR_host m c true h hm]; simp [hc]

/-- 708.2: a face-down permanent's base P/T is the one the face-down rule lists, not its printed one -/
theorem facedown_listed_pt (base : Nat → Int × Int) (g : Game) (i : Nat) (prof : (Int × Int) × Nat)
    (h : downOf g i = none) (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = i)
    (hb : onBf o = true) (hl : FaceDownLoop.canHideLayout o = true)
    (hp : (g.objs.any (fun o => o.partOf == some i && !FaceDownLoop.canHideLayout o)) = false) :
    baseFD base ((FaceDownLoop.faceDownE i prof).run g) i = prof.1 := by
  unfold baseFD
  rw [(FaceDownLoop.faceDown_timestamp g i prof o h ho hi hb hl hp).2.2]

end CR.SplitR101c3

import CR.GameBlock
import CR.PhasedReaders
/-!
# 702.16f-i protection against blockers and "from A and from B" (R32); 702.26b for blocks — LEAF

* 702.16f: an attacking creature with protection from a quality can't be blocked by a creature that
  has it (evOK: the loop's per-pair block check reads the attacker's live protection) — prot_unblockable
* 702.16g/h/i: "protection from A and from B" / "from each ..." are separate protection abilities: the
  instances are separate entries of the live parameter list (kwP6); protection holds iff ONE entry hits
  (prot_any), adding an entry never removes protection (prot_more)
* 702.26b: the creatures able to block are computed as though phased-out permanents did not exist,
  given that the live layer-6 keywords do not depend on them (kw6 reads "while" durations over all
  objects: 702.26f, GAPS 318 open)
  (blockers_rm), as are the candidate blocks (eligibleB_rm)
-/
namespace CR.KwProtBlock
open CR CR.Gm CR.PhasedReaders

/-- THEOREM (702.16f): an attacker with protection from a quality its would-be blocker has can't be blocked by it -/
theorem prot_unblockable (g : Game) (b a : Nat) (ao bo : GO) (ha : objById g a = some ao) (hb : objById g b = some bo)
    (hp : protFrom g ao bo.p = true) : evOK g b a = false := by
  simp [evOK, ha, hb, hp]

/-- the protection test over an explicit list of (keyword, parameter) entries -/
def protIn (g : Game) (l : List (Nat × Nat)) (s : SB.Perm) : Bool :=
  l.any fun v => v.1 == SB.Flag.protection && Qual.hits g v.2 s

theorem protFrom_eq (g : Game) (o : GO) (s : SB.Perm) : protFrom g o s = protIn g (kwP6 g o) s := rfl

/-- THEOREM (702.16g/h/i): protection holds iff one of the separate protection instances hits -/
theorem prot_any (g : Game) (l : List (Nat × Nat)) (s : SB.Perm) :
    protIn g l s = true ↔ ∃ q, (SB.Flag.protection, q) ∈ l ∧ Qual.hits g q s = true := by
  simp only [protIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, q⟩, hm, hk, hq⟩; simp only at hk hq; subst hk; exact ⟨q, hm, hq⟩
  · rintro ⟨q, hm, hq⟩; exact ⟨_, hm, rfl, hq⟩

/-- THEOREM (702.16g): "from A and from B" = the two instances: each one alone already protects -/
theorem prot_more (g : Game) (l l' : List (Nat × Nat)) (s : SB.Perm) (h : protIn g l s = true) : protIn g (l ++ l') s = true := by
  simp only [protIn, List.any_append, Bool.or_eq_true]; exact .inl h

/-- THEOREM (702.26b): the creatures able to block ignore phased-out permanents -/
theorem blockers_rm (g : Game) (dp : Nat) (hk : ∀ o, kw6 (rmPh g) o = kw6 g o) : blockersOf (rmPh g) dp = blockersOf g dp := by
  unfold blockersOf; simp only [hk]
  exact congrArg _ (filter_rm _ (fun o h => by simp [onBf_ph o h]) g.objs)

theorem eligibleB_rm (g : Game) (dp : Nat) (atk : List Nat) (hk : ∀ o, kw6 (rmPh g) o = kw6 g o) : eligibleB (rmPh g) dp atk = eligibleB g dp atk := by
  unfold eligibleB; rw [blockers_rm g dp hk]

end CR.KwProtBlock

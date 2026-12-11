import CR.EvasionM
/-!
# W2 warm-up: landwalk instances (702.14d) and "protection from each" (702.16i) on the machine

Keyword instances with a parameter live in the object's live keyword-parameter list (kwP6: layer-6
result of the printed/copied instances and the effects). Landwalk (walksVs) and protection (protFrom)
read that list instance by instance. Quantified over every game, object and quality.
-/
namespace CR.CovW2_W1c
open CR CR.Gm

/-- THEOREM (702.14d): landwalk abilities don't cancel one another: the attacker's landwalk is checked
against the lands the defending player controls only; it does not depend on any other object's abilities
(a blocker's own landwalk changes nothing: two blockers with the same controller give the same verdict),
and one matching instance suffices whatever other landwalk instances the attacker has -/
theorem landwalk_no_cancel (g : Game) (ao bo bo' : GO) (h : bo.p.ctrl = bo'.p.ctrl) (v : Nat × Nat)
    (hv : v ∈ kwP6 g ao) (hf : v.1 = SB.Flag.landwalk) (l : GO) (hl : l ∈ g.objs) (hz : l.zone = .battlefield)
    (hc : l.p.ctrl = bo.p.ctrl) (ht : l.p.hasType SB.CT.land = true) (hq : Qual.hits g v.2 l.p = true) :
    walksVs g ao bo.p.ctrl = walksVs g ao bo'.p.ctrl ∧ walksVs g ao bo.p.ctrl = true := by
  refine ⟨by rw [h], ?_⟩
  unfold walksVs; rw [List.any_eq_true]
  refine ⟨v, hv, ?_⟩
  simp only [hf, beq_self_eq_true, Bool.true_and, List.any_eq_true]
  exact ⟨l, hl, by simp [hz, hc, ht, hq]⟩

theorem any_filter (l : List (Nat × Nat)) (f : Nat) (P : Nat → Bool) :
    l.any (fun v => v.1 == f && P v.2) = (l.filter (·.1 == f)).any (fun v => P v.2) := by
  rw [List.any_filter]

/-- THEOREM (702.16i): "protection from each [A, B, ...]" behaves as separate protection abilities, one per
quality: an object whose live keyword list has one protection instance per quality is protected from a
source exactly when the source has at least one of the qualities -/
theorem protection_each (g : Game) (o : GO) (qs : List Nat) (s : SB.Perm)
    (hk : (kwP6 g o).filter (·.1 == SB.Flag.protection) = qs.map (fun q => (SB.Flag.protection, q))) :
    protFrom g o s = qs.any (fun q => Qual.hits g q s) := by
  unfold protFrom
  rw [any_filter (kwP6 g o) SB.Flag.protection (fun q => Qual.hits g q s), hk, List.any_map]; rfl

end CR.CovW2_W1c

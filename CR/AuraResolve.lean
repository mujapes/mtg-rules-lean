import CR.GameValidStackP6
/-!
# 608.2b / 608.3b / 608.3c: targets on resolution and Aura spells, on the loop's resolution (R24)

`effT0` is the loop's resolution of one stack entry (GameValidStackP6), `auraRes` its Aura step.
Over all window states, entries, tables and legality tests:
* 608.2b  a spell all of whose targets are illegal does not resolve: it leaves the stack for its
          owner's graveyard and none of its instructions happen (fizzle_spell); an ability in that
          case does nothing (fizzle_ability)
* 608.2b  with at least one legal target (or no targets) the effect runs (resolves_if_legal)
* 608.3c  a resolving Aura spell becomes a permanent attached to its (first still legal) target
          (aura_attached); 608.3a a non-Aura permanent or an ability is not attached to anything
          by resolution (nonaura_same, ability_same)
* 608.3b  an Aura spell with no legal target left is not attached by resolution (no_target_same)
-/
namespace CR.AuraResolve
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- 608.2b: every target illegal: a spell goes to the graveyard instead of resolving -/
theorem fizzle_spell (tbl dest tgt legal) (x : Nat × Nat) (s : WG) (hw : isWard x = false)
    (hne : (tgt x).isEmpty = false) (hil : (tgt x).any (legalG legal s.g x.1) = false) (hs : isSpell x = true) :
    effT0 tbl dest tgt legal x s = leaveStack s x.1 .graveyard := by
  unfold effT0; simp [hw, hne, hil, hs]

/-- 702.5a: an Aura with an illegal enchant target leaves the stack
without entering the battlefield. -/
theorem enchant_target_fizzles (tbl dest tgt legal) (x : Nat × Nat) (s : WG) (o : GO) (target : Tgt)
    (spell : isSpell x = true) (targets : tgt x = [target])
    (source : objById s.g x.1 = some o) (unsuitable : stackAuraTargetOK s.g o target = false) :
    effT tbl dest tgt legal x s = leaveStack s x.1 .graveyard := by
  apply fizzles tbl dest tgt legal x s (by simp [targets]) _ spell
  intro t chosen
  rw [targets, List.mem_singleton] at chosen
  subst t
  simp [legalG, source, unsuitable]

/-- 608.2b: an ability whose targets are all illegal does nothing -/
theorem fizzle_ability (tbl dest tgt legal) (x : Nat × Nat) (s : WG) (hw : isWard x = false)
    (hne : (tgt x).isEmpty = false) (hil : (tgt x).any (legalG legal s.g x.1) = false) (hs : isSpell x = false) :
    effT0 tbl dest tgt legal x s = s := by
  unfold effT0; simp [hw, hne, hil, hs]

/-- 608.2b: no targets, or one still legal: the effect is carried out (then the Aura step) -/
theorem resolves_if_legal (tbl dest tgt legal) (x : Nat × Nat) (s : WG) (hw : isWard x = false)
    (hl : ((tgt x).isEmpty || (tgt x).any (legalG legal s.g x.1)) = true) :
    effT0 tbl dest tgt legal x s =
      auraRes (tgt x) (legalG legal s.g x.1) x (effF (maskTbl (refTbl s.g tbl) tgt (legalG legal s.g x.1)) dest x (if isSpell x then s else curSet x (tgt x) legal s)) := by
  unfold effT0; simp only [hw, Bool.false_eq_true, if_false]; rw [if_pos hl]

/-- 608.3c: the new permanent is an Aura and a target is still legal: it is attached to it -/
theorem aura_attached (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG) (t : Tgt) (o : GO)
    (hs : isSpell x = true) (ht : ts.find? ok = some t) (ho : resolvedPermanent s.g x.1 = some o) (ha : o.p.aura = true) :
    auraRes ts ok x s = { s with g := attachT s.g o.p.id t } := by
  simp [auraRes, hs, ht, ho, ha]

/-- 608.3a: a non-Aura permanent spell is not attached by resolution -/
theorem nonaura_same (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG) (o : GO)
    (ho : resolvedPermanent s.g x.1 = some o) (ha : o.p.aura = false) : auraRes ts ok x s = s := by
  unfold auraRes; split
  · split
    · rename_i o' h1 h2; rw [ho] at h2; cases h2; simp [ha]
    · rfl
  · rfl

/-- abilities are never attached by resolution -/
theorem ability_same (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG) (hs : isSpell x = false) :
    auraRes ts ok x s = s := by
  simp [auraRes, hs]

/-- 608.3b: no legal target left: the Aura step does nothing -/
theorem no_target_same (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG) (h : ts.find? ok = none) :
    auraRes ts ok x s = s := by
  unfold auraRes; split
  · rw [h]
  · rfl

end CR.AuraResolve

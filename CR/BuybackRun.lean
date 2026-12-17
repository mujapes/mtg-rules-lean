import CR.GameValidStack
/-!
# 702.27 buyback in the loop: the resolving spell's destination

702.27a: "if the buyback cost was paid, put this spell into its owner's hand instead of into that
player's graveyard as it resolves". The loop already sends a resolving spell's card to
`safeZ (dest id)` (608.2n, effF) and a fizzled / countered one to the graveyard (608.2b, 701.6a)
without consulting `dest`. Buyback is therefore one combinator on `dest`: `paid id` = the
additional cost was paid when that stack object was cast (601.2b/f-h; a recast is a new object,
400.7, so the flag never carries over).
-/
namespace CR.BuybackRun
open CR CR.Gm CR.GameValid CR.GameValidStack

def bbDest (paid : Nat → Bool) (base : Nat → Zone) : Nat → Zone :=
  fun i => if paid i then .hand else base i

/-- 702.27a: a resolving spell with buyback paid goes to its owner's hand -/
theorem paid_to_hand (tbl) (paid : Nat → Bool) (base : Nat → Zone) (x : Nat × Nat) (s : WG)
    (hs : isSpell x = true) (hp : paid x.1 = true) (up : spellUsesFaceDownProfile s.g x.1 = false) :
    effF tbl (bbDest paid base) x s = leaveStack (sxoRun (effCC tbl x s)) x.1 .hand := by
  simp [effF, hs, bbDest, hp, resolveSpellExit_other _ _ _ .hand (.inl (by decide)) (.inl (by decide)),
    spellResolutionZone, reboundApplies, up, safeZ]

/-- unpaid: nothing changes -/
theorem unpaid_same (tbl) (paid : Nat → Bool) (base : Nat → Zone) (x : Nat × Nat) (s : WG)
    (hp : paid x.1 = false) : effF tbl (bbDest paid base) x s = effF tbl base x s := by
  simp [effF, bbDest, hp]

/-- 702.27a "as it resolves" (ruling: a countered or fizzled buyback spell goes to the
graveyard): when every target is illegal the card goes to the graveyard, buyback or not -/
theorem fizzle_to_gy (tbl) (paid : Nat → Bool) (base : Nat → Zone) (tgt legal) (x : Nat × Nat) (s : WG)
    (hne : (tgt x).isEmpty = false) (hl : ∀ t ∈ tgt x, legalG legal s.g x.1 t = false)
    (hs : isSpell x = true) :
    effT tbl (bbDest paid base) tgt legal x s = leaveStack s x.1 .graveyard :=
  fizzles tbl _ tgt legal x s hne hl hs

end CR.BuybackRun

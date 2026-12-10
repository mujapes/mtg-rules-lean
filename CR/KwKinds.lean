import CR.Keywords
/-!
# What kind of ability each keyword is (R33 breadth): 702.Xa "X is a static / evasion / triggered /
# activated ability", and "the X rules function no matter what zone"

The loop represents a keyword instance as one of four kinds (CR/Keywords.Kw): a static flag
(`.flag`, read by the rules that consult it), a trigger pattern (`.trig`, 603), an activated ability
(`.act`, 602) or a cast permission (`.cast`, 601.3). The kind decides what the keyword can ever do:
a static keyword never puts anything on the stack and adds no ability to activate (113.3d), a
triggered keyword adds exactly one trigger pattern per instance, an activated one exactly one
ability. The CR's classification is the card-data obligation of entering each keyword as:

* static (`.flag`): 702.2a deathtouch, 702.3a defender, 702.4a double strike, 702.7a first strike,
  702.10a haste, 702.12a indestructible, 702.15a lifelink, 702.17a reach, 702.19a trample,
  702.20a vigilance, 702.22a banding, 702.90a infect, 702.164a toxic, 702.64a absorb, 702.136a riot,
  702.114a devoid (characteristic-defining), 702.195a storied
* evasion, a kind of static ability restricting blocks: 702.9a flying, 702.13a intimidate,
  702.14b landwalk, 702.28a shadow, 702.31a horsemanship, 702.36a fear, 702.111a menace, 702.118a skulk
* triggered (`.trig`): 702.23a rampage, 702.25a flanking, 702.39a provoke, 702.45a bushido,
  702.55a haunt, 702.68a frenzy, 702.83a exalted, 702.91a battle cry, 702.92a living weapon,
  702.93a undying, 702.110a exploit, 702.121a melee, 702.123a fabricate, 702.134a mentor,
  702.135a afterlife, 702.144a demonstrate, 702.149a training, 702.189a firebending
* activated (`.act`): 702.49a ninjutsu, 702.57a forecast, 702.65a aura swap, 702.128a embalm,
  702.129a eternalize, 702.141a encore, 702.151a reconfigure
Damage keywords (702.2d deathtouch, 702.15d lifelink, 702.80c wither, 702.90e infect) are read from
the source's characteristics, not its zone (`srcHas`); 702.2e/702.80b: a source that left its zone is
read through its last known characteristics (the Perm the effect kept).
-/
namespace CR.KwKinds
open CR CR.Gm

inductive Kind | static | triggered | activated | castPerm
  deriving DecidableEq

def kindOf : Kw → Kind
  | .flag _ => .static
  | .trig _ => .triggered
  | .act _ => .activated
  | .cast _ => .castPerm

/-- THEOREM (113.3d): a static keyword adds no trigger, no activated ability and no cast permission -/
theorem static_inert (k : Kw) (h : kindOf k = .static) : kwPats [k] = [] ∧ kwAbs [k] = [] ∧ kwCasts [k] = [] := by
  cases k <;> simp_all [kindOf, kwPats, kwAbs, kwCasts]

/-- THEOREM (603): a triggered keyword adds exactly one trigger pattern and nothing else -/
theorem triggered_one (k : Kw) (h : kindOf k = .triggered) : (kwPats [k]).length = 1 ∧ kwAbs [k] = [] ∧ kwBits [k] = 0 := by
  cases k <;> simp_all [kindOf, kwPats, kwAbs, kwBits]

/-- THEOREM (602): an activated keyword adds exactly one activated ability and no trigger -/
theorem activated_one (k : Kw) (h : kindOf k = .activated) : (kwAbs [k]).length = 1 ∧ kwPats [k] = [] ∧ kwBits [k] = 0 := by
  cases k <;> simp_all [kindOf, kwPats, kwAbs, kwBits]

/-- THEOREM: a keyword list of static keywords only adds no trigger (the general list form) -/
theorem statics_no_trig (ks : List Kw) (h : ∀ k ∈ ks, kindOf k = .static) : kwPats ks = [] := by
  apply kwPats_flags; intro k hk; have := h k hk; cases k <;> simp_all [kindOf]

/-- 702.2d/15d/80c/90e: a damage keyword is a property of the source's characteristics -/
def srcHas (p : SB.Perm) (bit : Nat) : Bool := p.has bit

/-- THEOREM: two sources with the same characteristics, in any zones, agree on every damage keyword -/
theorem srcHas_zone (o o' : GO) (h : o.p = o'.p) (bit : Nat) : srcHas o.p bit = srcHas o'.p bit := by rw [h]

end CR.KwKinds

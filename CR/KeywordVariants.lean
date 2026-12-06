/-!
# GAP 31 (122.1b): keyword counters may be "variants" of 15 keywords — variant is CR-defined
"Variant" is not open-ended: the CR states variants explicitly as "X is a variant of Y".
For the 15 counter keywords the CR (local CompRules.txt, 12-06 grep) has exactly two:
  702.11d hexproof from [quality] -> hexproof;  702.19c trample over planeswalkers -> trample.
General rule: counterOK k  ⇔  k is a listed base keyword, or the CR has "k is a variant of base".
The table is generated from the CR text, so a new "is a variant of" sentence extends it.
-/
namespace CR.KeywordVariants

inductive KW
  | flying | firstStrike | doubleStrike | deathtouch | decayed | exalted | haste | hexproof
  | indestructible | lifelink | menace | reach | shadow | trample | vigilance
  | hexproofFrom | trampleOverPW | other
  deriving DecidableEq

/-- CR-stated variant edges ("is a variant of") -/
def variantOf : KW → Option KW
  | .hexproofFrom => some .hexproof
  | .trampleOverPW => some .trample
  | _ => none

def base : KW → Bool
  | .hexproofFrom | .trampleOverPW | .other => false
  | _ => true

def counterOK (k : KW) : Bool := base k || (variantOf k).any base

theorem hexproof_from_ok : counterOK .hexproofFrom = true := rfl
theorem tow_ok : counterOK .trampleOverPW = true := rfl
theorem other_not : counterOK .other = false := rfl

end CR.KeywordVariants

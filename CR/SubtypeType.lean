import CR.SBA
/-!
# 205.3d: subtypes go with their card types
An object can't have a subtype that doesn't correspond to one of its card types (205.3d). So when
an effect removes a card type, the subtypes of that type go too (205.1a/b: e.g. a creature that
stops being a creature loses its creature types). `typeOf st` is the card type (CT bit) whose
subtype list (205.3g-n) contains st.
-/
namespace SubtypeType

/-- subtype with card type t (none: a subtype with no type constraint) fits h -/
def fits (h : CR.SB.Perm) : Option Nat → Bool
  | none => true
  | some t => h.hasType t

theorem fits_congr (a b : CR.SB.Perm) (e : a.hasType = b.hasType) : fits a = fits b := by
  funext o; cases o <;> simp [fits, e]

/-- 205.3d: every subtype of h belongs to one of its card types -/
def subsOK (typeOf : Nat → Option Nat) (h : CR.SB.Perm) : Bool := h.subs.all (fun st => fits h (typeOf st))

/-- 205.3d applied after a type change: drop the subtypes whose card type is gone -/
def clean (typeOf : Nat → Option Nat) (h : CR.SB.Perm) : CR.SB.Perm :=
  { h with subs := h.subs.filter (fun st => fits h (typeOf st)) }

theorem hasType_clean (typeOf : Nat → Option Nat) (h : CR.SB.Perm) (t : Nat) :
    (clean typeOf h).hasType t = h.hasType t := by
  simp only [clean, CR.SB.Perm.hasType]; rfl

/-- THEOREM (205.3d): after cleaning, every remaining subtype matches a card type -/
theorem clean_ok (typeOf : Nat → Option Nat) (h : CR.SB.Perm) : subsOK typeOf (clean typeOf h) = true := by
  simp only [subsOK, List.all_eq_true, hasType_clean]
  intro st hst
  simp only [clean, List.mem_filter] at hst
  exact hst.2

/-- cleaning keeps every subtype that was already legal -/
theorem clean_id (typeOf : Nat → Option Nat) (h : CR.SB.Perm) (hok : subsOK typeOf h = true) : clean typeOf h = h := by
  simp only [subsOK, List.all_eq_true] at hok
  cases h; simp only [clean, CR.SB.Perm.mk.injEq, and_true, true_and]
  exact List.filter_eq_self.2 hok

/-- THEOREM (205.3d + 303.4a): once subtypes are cleaned, "enchant [subtype]" only accepts a
permanent that also has the subtype's card type (an enchant-Forest Aura can't stay on a Forest
that stopped being a land) -/
theorem clean_contains (typeOf : Nat → Option Nat) (h : CR.SB.Perm) (st : Nat)
    (hs : (clean typeOf h).subs.contains st = true) : fits h (typeOf st) = true := by
  simp only [clean, List.contains_iff_mem, List.mem_filter] at hs
  exact hs.2

end SubtypeType

/-!
# GAP 14 (106.7 "could produce" is recursive; Exotic Orchard / Reflecting Pool cycles)
Our rule: the answer is the LEAST fixed point of the one-step "could produce" map, reached by
iterating from nothing. A set of facts is `α → Bool` (α = source × mana type); `f` is monotone
(more known production never removes production). Circular pairs of Orchards that only copy each
other then produce NOTHING (least point), matching the WotC 2009-02-01 Exotic Orchard ruling: "won't help each other unless some other land allows one of them to actually produce" (Orchard + opp Orchard + Reflecting Pool = none).
-/
namespace CR.Could

def le {α} (a b : α → Bool) : Prop := ∀ x, a x = true → b x = true

def Mono {α} (f : (α → Bool) → (α → Bool)) : Prop := ∀ a b, le a b → le (f a) (f b)

def iter {α} (f : (α → Bool) → (α → Bool)) : Nat → (α → Bool)
  | 0 => fun _ => false
  | n + 1 => f (iter f n)

/-- every iterate stays below ANY pre-fixed point: so a stable iterate is the least fixed point -/
theorem iter_below {α} (f : (α → Bool) → (α → Bool)) (hm : Mono f) (x : α → Bool) (hx : le (f x) x) :
    ∀ n, le (iter f n) x := by
  intro n; induction n with
  | zero => intro _ h; simp [iter] at h
  | succ n ih => intro y hy; exact hx y (hm _ _ ih y hy)

/-- the chain only grows -/
theorem iter_mono {α} (f : (α → Bool) → (α → Bool)) (hm : Mono f) : ∀ n, le (iter f n) (iter f (n+1)) := by
  intro n; induction n with
  | zero => intro _ h; simp [iter] at h
  | succ n ih => exact hm _ _ ih

/-- if two consecutive iterates agree, that is a fixed point below every other fixed point -/
theorem stable_least {α} (f : (α → Bool) → (α → Bool)) (hm : Mono f) (n : Nat)
    (hs : iter f (n+1) = iter f n) :
    f (iter f n) = iter f n ∧ ∀ x, f x = x → le (iter f n) x :=
  ⟨hs, fun x hx => iter_below f hm x (by rw [hx]; exact fun _ h => h) n⟩

/-- two Orchards copying only each other (α = Bool: which orchard, one mana type): nothing -/
def orchards (s : Bool → Bool) : Bool → Bool := fun o => s (!o)
example : iter orchards 1 = iter orchards 0 := by funext o; rfl
end CR.Could

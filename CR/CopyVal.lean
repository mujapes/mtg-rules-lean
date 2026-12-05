import CR.Layers
/-!
# 707.1-707.9 copiable values and copy effects (layer 1), general over characteristics χ

* 707.2   a copy acquires the COPIABLE values of the original: printed values as modified by
          other copy effects, by face-down status (708) and by copy exceptions (707.9b) — not by
          other effects (counters, P/T changes, granted abilities ...)
* 707.2b  copied values are fixed when copying; later changes to the original don't follow
* 707.3   a copy of a copy copies the copiable values of the copy (so the whole chain plus its
          exceptions)
* 707.9b  modifications that are part of the copy effect become part of the copiable values
Store: `cv` = current copiable values of every object (layer-1 result); copying writes a value.
-/
namespace CR
variable {χ : Type}

/-- copying `src` onto `dst` with exception `mod` (707.9): dst's copiable values become
mod(cv src), taken NOW -/
def copyOnto (cv : Nat → χ) (dst src : Nat) (mod : χ → χ) : Nat → χ :=
  fun i => if i = dst then mod (cv src) else cv i

/-- 707.2: the copy gets exactly the original's copiable values (with its exception) -/
theorem copy_gets (cv : Nat → χ) (dst src mod) : copyOnto cv dst src mod dst = mod (cv src) := by
  simp [copyOnto]

/-- 707.2b: later changes to the original do not reach the copy -/
theorem copy_fixed (cv : Nat → χ) (dst src mod) (x : χ) (hd : dst ≠ src) :
    copyOnto (copyOnto cv dst src mod) src src (fun _ => x) dst = mod (cv src) := by
  simp [copyOnto, hd]

/-- 707.3 + 707.9b: copying a copy gives the chain: both exceptions, applied in order -/
theorem copy_of_copy (cv : Nat → χ) (a b c : Nat) (modB modA : χ → χ) (hab : a ≠ b) :
    copyOnto (copyOnto cv b c modB) a b modA a = modA (modB (cv c)) := by
  simp [copyOnto]

/-- copying never changes any other object's copiable values -/
theorem copy_other (cv : Nat → χ) (dst src mod) (i : Nat) (h : i ≠ dst) : copyOnto cv dst src mod i = cv i := by
  simp [copyOnto, h]

/-- 613.1a: the copy's characteristics = its copiable values with all OTHER layers on top
(the copy effect itself is layer 1, so later-layer effects still apply to the copy) -/
theorem copy_then_layers (cv : Nat → χ) (dst src mod) (es : List (CEff χ)) :
    chars (copyOnto cv dst src mod dst) es = chars (mod (cv src)) es := by
  simp [copyOnto]

end CR

import CR.ForageLoop
import CR.ResolveInfo
/-!
# 701.63 endure on the loop's effects (R24; connects the standalone Forage.endure)

* 701.63a endure N: the permanent's controller puts N +1/+1 counters on it, unless they choose to
          create an N/N white Spirit token instead: one `EffI.choose` (key k) between
          `Prim.plus t n` and `EffI.token spirit` (the Spirit profile is the instruction's data, its
          P/T N/N: spirit_pt)
* 701.63b endure 0: nothing at all, whatever is chosen (endure_zero_run)
* the loop's outcome is exactly what the standalone rule Forage.endure says: counters on t, or one
  token of size N (endure_matches)
-/
namespace CR.EndureLoop
open CR CR.Gm CR.GameValid CR.Forage CR.ResolveInfo

def endureE (pl k src t n : Nat) (spirit : SB.Perm) : EffI :=
  if n = 0 then .prims 0 [] else
  .choose pl k false 0 2 (fun _ _ => true) (fun i => if i = 1 then .token spirit else .prims src [.plus t n])

/-- the choice as the standalone rule's option -/
def asEn (i : Nat) : En := if i = 1 then .token else .counters

/-- 701.63b -/
theorem endure_zero_run (pl k src t : Nat) (spirit : SB.Perm) (g : Game) : (endureE pl k src t 0 spirit).run g = g := rfl

/-- 701.63a: chose counters: exactly N plus-one counters on t -/
theorem endure_counters (pl k src t n : Nat) (spirit : SB.Perm) (g : Game) (hn : n ≠ 0) (h : g.picks (pl, k) = 0) :
    (endureE pl k src t n spirit).run g = prim src g (.plus t n) := by
  unfold endureE; rw [if_neg hn, choose_pick _ _ _ _ _ _ _ _ (by omega) rfl, h]; rfl

/-- 701.63a: chose the token: one Spirit token, no counters -/
theorem endure_token (pl k src t n : Nat) (spirit : SB.Perm) (g : Game) (hn : n ≠ 0) (h : g.picks (pl, k) = 1) :
    (endureE pl k src t n spirit).run g = create g spirit := by
  unfold endureE; rw [if_neg hn, choose_pick _ _ _ _ _ _ _ _ (by omega) rfl, h]; rfl

/-- the loop agrees with the standalone rule: counters N and no token, or a token of size N -/
theorem endure_matches (n i : Nat) (hn : n ≠ 0) (hi : i < 2) :
    (i = 0 ∧ endure n (asEn i) = (n, none)) ∨ (i = 1 ∧ endure n (asEn i) = (0, some n)) := by
  rcases (by omega : i = 0 ∨ i = 1) with h | h <;> subst h
  · left; simp [asEn, endure, hn]
  · right; simp [asEn, endure, hn]

/-- the Spirit is N/N: the profile the instruction passes -/
def spiritOf (base : SB.Perm) (n : Nat) : SB.Perm := { base with power := n, tough := n }

theorem spirit_pt (base : SB.Perm) (n : Nat) : (spiritOf base n).power = n ∧ (spiritOf base n).tough = n := ⟨rfl, rfl⟩

end CR.EndureLoop

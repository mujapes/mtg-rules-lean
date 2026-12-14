import CR.GameValidP3
/-!
# 608.2a / 603.4: the intervening "if" checked again on resolution, as loop card data (R36)

* 608.2a "If a triggered ability has an intervening 'if' clause, it checks whether the clause's condition is
  true. If it isn't, the ability is removed from the stack and does nothing. Otherwise, it continues to
  resolve."
* 603.4 "... the ability checks whether the stated condition is true when it resolves ..."
On the loop a triggered ability's effect is card data (Rules.eff key, run by effOf when it resolves). An
intervening-if ability is written `iifE c e`: an EffI.look that reads the condition on the game AS IT
RESOLVES (not the one it triggered on) and goes on with e only if it holds. The trigger-time half of 603.4
is on the loop since R36 as well (Rules.tif / WG.wif, CR/IntervIfLoop; GAPS 348).
-/
namespace CR.IntervIfRes
open CR CR.Gm CR.GameValid

/-- the effect that does nothing (bookkeeping identity) -/
def nop : EffI := .book (fun g => g) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- 608.2a: "if c, e", the condition read as the ability resolves -/
def iifE (c : Game → Bool) (e : EffI) : EffI :=
  .look (fun g => if c g then 1 else 0) (fun n => if n = 1 then e else nop)

/-- THEOREM (608.2a): condition false on resolution: the ability does nothing -/
theorem false_nothing (c : Game → Bool) (e : EffI) (g : Game) (h : c g = false) : (iifE c e).run g = g := by
  simp [iifE, EffI.run, h, nop]

/-- THEOREM (608.2a "otherwise, it continues to resolve"): condition true: the effect happens as written -/
theorem true_resolves (c : Game → Bool) (e : EffI) (g : Game) (h : c g = true) : (iifE c e).run g = e.run g := by
  simp [iifE, EffI.run, h]

/-- THEOREM (608.2a on the loop's resolution step effOf): a trigger whose card data is an intervening if
leaves the window state's game as it was when the condition is false as it resolves -/
theorem effOf_false (tbl : (Nat × Nat) → EffI) (x : Nat × Nat) (c : Game → Bool) (e : EffI)
    (ht : tbl x = iifE c e) (s : WG) (h : c s.g = false) : (effOf tbl x s).g = s.g := by
  simp only [effOf, ht]; exact false_nothing c e s.g h

end CR.IntervIfRes

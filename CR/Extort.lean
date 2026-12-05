/-!
# 702.112 renown / 702.101 extort
* renown N: whenever it deals combat damage to a player, if it isn't renowned, put N +1/+1
  counters on it and it becomes renowned (intervening if, 603.4: one renown per creature)
* extort: whenever you cast a spell, you may pay {W/B}; if you do, each opponent loses 1 life and
  you gain life equal to the total life lost this way (modelled: every opponent loses exactly 1; replacement effects on life loss not yet applied)
-/
namespace CR.Ext

structure R where
  plus : Nat
  renowned : Bool

def renown (n : Nat) (r : R) : R := if r.renowned then r else ⟨r.plus + n, true⟩
theorem renown_once (n m : Nat) (r : R) : renown m (renown n r) = renown n r := by
  unfold renown; split <;> simp_all

/-- extort: opponents' life losses (a player at ≤ 0 still loses; life can go negative, 119.4/104.3a SBA later) -/
def extort (oppsLife : List Int) : List Int × Int := (oppsLife.map (· - 1), oppsLife.length)

theorem extort_gain (l : List Int) : (extort l).2 = l.length := rfl
/-- total life is conserved between you and your opponents in a two-player game -/
theorem extort_zero_sum (o me : Int) : ((extort [o]).1.sum + (me + (extort [o]).2)) = o + me := by
  simp [extort]; omega
end CR.Ext

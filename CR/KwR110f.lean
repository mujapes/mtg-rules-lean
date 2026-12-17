import CR.Game
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R110: tokens and copies that cease to exist, on the real SBA step (Gm.step: applies, act, run)

`act_gone`: an object off the battlefield that `ceases` gets SBA result none (run drops it: it
ceases to exist, no new object, no zone event), and its presence makes the SBA check apply.
* 111.7 `token_ceases`: a token in a zone other than the battlefield (phased-out excepted, 702.26d).
* 707.10a `copy_ceases_step`: a copy of a spell off the stack, a copy of a card off stack and battlefield.
-/
namespace CR.KwR110f
open CR CR.Gm

theorem act_gone (V : SB.G) (o : GO) (hb : onBf o = false) (hc : ceasesOn V o = true) : act V o = none := by
  simp [act, hb, hc]

theorem applies_of (g : Game) (o : GO) (ho : o ∈ g.objs) (hc : ceasesOn (bfView g) o = true) : Gm.applies g = true := by
  simp only [Gm.applies, Bool.or_eq_true]; exact .inl (.inr (List.any_eq_true.mpr ⟨o, ho, hc⟩))

/-- the object is dropped by the SBA run: run on o :: l is run on l -/
theorem run_drop (V : SB.G) (f : Nat) (o : GO) (l : List GO) (h : act V o = none) : run V f (o :: l) = run V f l := by
  simp [run, h]

theorem token_ceases (V : SB.G) (g : Game) (o : GO) (ho : o ∈ g.objs) (ht : o.token = true)
    (hz : o.zone ≠ .battlefield) (hp : o.zone ≠ .phased) :
    Gm.applies g = true ∧ act V o = none := by
  have hc : ceases o = true := by simp [ceases, ht, hz, hp]
  have hb : onBf o = false := by simp [onBf, hz]
  exact ⟨applies_of g o ho (by simpa [ht] using hc), act_gone V o hb (by simpa [ht] using hc)⟩

theorem copy_ceases_step (V : SB.G) (g : Game) (o : GO) (ho : o ∈ g.objs) (hc : o.copy = true)
    (hs : o.zone ≠ .stack) (hz : o.zone ≠ .battlefield) (hp : o.zone ≠ .phased)
    (unlinked : o.prepareSource = none)
    (closed : (bfView g).pendingCastCopies.contains o.p.id = false)
    (closedView : V.pendingCastCopies.contains o.p.id = false) :
    Gm.applies g = true ∧ act V o = none := by
  have hc' : ceases o = true := by simp [ceases, hc, hz, hp, hs]
  have hb : onBf o = false := by simp [onBf, hz]
  exact ⟨applies_of g o ho (by rw [ceasesOn_unlinked _ _ unlinked closed]; exact hc'),
    act_gone V o hb (by rw [ceasesOn_unlinked _ _ unlinked closedView]; exact hc')⟩
end CR.KwR110f

import CR.EnterAttacking
import CR.GameValidAllP1
/-!
# R95c leaf sweep: behaviour theorems on the loop's own functions (no hub edit)

* 613.7b  a continuous effect made by a resolving spell or ability gets its timestamp when it is
          created: the loop's control-changing effect is appended after every earlier one, and it
          is the one that applies (the newest wins, 613.7) (`new_control_effect_latest`)
* 702.26f a "for as long as" effect tracking a permanent ends when it phases out and is not
          revived by phasing in (`phased_out_ends_effects`, control effects)
* 508.4d  a creature put onto the battlefield attacking after blockers were declared is an
          unblocked creature: combat takes it in with no blocker (`joins_unblocked`)
-/
namespace CR.CovR95c
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (613.7b): the control-changing effect a resolving spell or ability creates receives its
timestamp at that moment: it is placed after every earlier control effect, and so it is the one
that decides the object's controller right after -/
theorem new_control_effect_latest (t pl : Nat) (g : Game) (o : GO) (ho : o.p.id = t) (hl : liveP g pl = true)
    (active : phasedEffectTarget g t = false)
    (hin : ctlIn ((EffI.control t pl).run g) pl = true) (hs : lsAllC ((EffI.control t pl).run g) = []) :
    ((EffI.control t pl).run g).ctleffs = g.ctleffs ++ [(t, pl, .game)] ∧
    ctlLive ((EffI.control t pl).run g) o = pl := by
  have e : ((EffI.control t pl).run g).ctleffs = g.ctleffs ++ [(t, pl, DDur.game)] := by
    simp [EffI.run, hl, active]
  refine ⟨e, ?_⟩
  rw [ctlLive_old _ _ hs]; unfold ctlOld; rw [e, List.filter_append]
  simp [ho, DDur.on, hin]

/-- THEOREM (508.4d): a creature that joins combat by being put onto the battlefield attacking
after blockers were declared is unblocked: taking it in adds no block, and no recorded block is
of it (every recorded block is of an attacker that was already there) -/
theorem joins_unblocked (s : CC) (i : Nat) (ha : i ∉ s.atk) (hb : ∀ b ∈ s.blk, b.2 ∈ s.atk)
    (hj : s.c.ps.s.g.joinBlk.drop s.joinedB = []) :   -- W3b: no creature put onto the battlefield blocking in the same move (509.4)
    (absorb s).blk = s.blk ∧ ∀ b ∈ (absorb s).blk, b.2 ≠ i :=
  have e0 : (absorb s).blk = s.blk := by
    show s.blk ++ (s.c.ps.s.g.joinBlk.drop s.joinedB).filter _ = s.blk
    rw [hj]; simp
  ⟨e0, fun b h e => ha (e ▸ hb b (e0 ▸ h))⟩

/-- a "for as long as o remains on the battlefield" duration is over while o is phased out -/
theorem tie_off (g : Game) (o : Nat) (h : ∀ x ∈ g.objs, x.p.id = o → x.zone = .phased) :
    DDur.on g (DDur.tie o) = false := by
  simp only [DDur.on, DDur.tie, liveObjs]
  rw [List.any_eq_false]
  intro x hx
  have hx' := (List.mem_filter.mp hx).1
  by_cases hid : x.p.id = o
  · simp [h x hx' hid]
  · simp [hid]

theorem phased_control_skipped (g : Game) (target player : Nat)
    (phased : phasedEffectTarget g target = true) :
    (EffI.control target player).run g = g := by
  simp [EffI.run, phased]

theorem phased_type_skipped (g : Game) (target : Nat) (set : Bool) (types : Nat)
    (creature : Bool) (subtypes : List Nat) (eot : Bool) (pt : Option (Int × Int))
    (drop : Nat → Bool) (phased : phasedEffectTarget g target = true) :
    (EffI.typeC target set types creature subtypes eot pt drop).run g = g := by
  simp [EffI.run, phased]

open CR.GameValidAll in
/-- THEOREM (702.26f): a continuous effect with a "for as long as" duration that tracks a permanent
ends when that permanent phases out (it can no longer see it): after the loop's end-of-phasing
sweep (phEnd) no control-changing effect tied to the phased-out permanent is left, so it does not
come back when the permanent phases in -/
theorem phased_out_ends_effects (g : Game) (o t pl : Nat) (h : ∀ x ∈ g.objs, x.p.id = o → x.zone = .phased) :
    (t, pl, DDur.tie o) ∉ (phEnd g).ctleffs := by
  intro hm
  have := (List.mem_filter.mp hm).2
  rw [tie_off g o h] at this
  cases this

end CR.CovR95c

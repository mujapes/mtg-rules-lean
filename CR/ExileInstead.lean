import CR.GameValidStackP8
/-!
# 614.6 "exile it instead" on the loop's destroy and sacrifice (R13)

Before R13, `EffI.replZ` (GameValidStackP8: the 614.6 zone replacement applied to a whole effect)
rewrote the destination of `.leave`, `.move`, `.first` and `.fromOut` but left `EffI.destroy` and
`EffI.sacrifice` alone: their destination was fixed (graveyard, or exile by a finality counter),
so "if a permanent would be put into a graveyard, exile it instead" did not apply to a destroyed or
sacrificed permanent. R13 gives both a replacement argument `rz` (id = none; replZ composes into
it). Order with the finality counter (122.1h), both replacing "would be put into a graveyard":
the other replacement first, then finality on what still goes to the graveyard (as Game.dieZ for
SBA deaths, OWN CALL, HOLES-FILLED 616.1). Shield counters (122.1c) and indestructible (702.12b) act
before any zone is chosen: a destroy they stop moves nothing whatever the replacement says.
-/
namespace CR.ExileInstead
open CR CR.Gm CR.GameValid

/-- W1: with no regeneration shield in the game, the destruction replacement is the shield counter alone -/
theorem repOff_plain (g : Game) (t : Nat) (hr : ∀ x ∈ g.objs, x.rgn = []) : repOff g t = shieldOff g t := by
  unfold repOff shieldOff; congr 1; apply List.map_congr_left; intro x hx; split
  · simp [destructionReplacement, shF, dRep, regAlive, hr x hx]
  · rfl

theorem noregen_o {g : Game} {t : Nat} {o : GO} (hf : findBf g t = some o) (hr : ∀ x ∈ g.objs, x.rgn = []) :
    regenerationShieldApplies g o = false := by
  simp [regenerationShieldApplies, regAlive, hr o (List.mem_of_find?_eq_some hf)]

/-- 614.6: "exile instead" turns a destroy into a move to exile -/
theorem destroy_exiled (rz : Zone → Zone) (hr0 : rz .graveyard = .exile) (g : Game) (t : Nat) (o : GO)
    (hf : findBf g t = some o) (hi : o.p.has SB.Flag.indestr = false)
    (hs : o.p.ctrs.contains SB.CK.shield = false) (hr : ∀ x ∈ g.objs, x.rgn = []) :
    (EffI.destroy t rz).run g = StickerClock.renewMoved g (moveBf g t .exile) := by
  simp only [EffI.run, destroyZ, hf, hi, hs, noregen_o hf hr, Bool.false_or, Bool.false_eq_true, ite_false]; simp [finAfter, hr0]

/-- 614.6 + 701.21a: also a sacrifice -/
theorem sacrifice_exiled (rz : Zone → Zone) (hr : rz .graveyard = .exile) (g : Game) (t : Nat) (o : GO)
    (hf : findBf g t = some o) :
    (EffI.sacrifice t rz).run g = StickerClock.renewMoved g (moveBf g t .exile) := by
  simp only [EffI.run, sacZ, hf]; simp [finAfter, hr]

/-- 122.1c before 614.6: a shield counter still stops the destruction: nothing moves -/
theorem shield_first (rz : Zone → Zone) (g : Game) (t : Nat) (o : GO)
    (hf : findBf g t = some o) (hi : o.p.has SB.Flag.indestr = false)
    (hs : o.p.ctrs.contains SB.CK.shield = true) (hr : ∀ x ∈ g.objs, x.rgn = []) :
    (EffI.destroy t rz).run g = shieldOff g t := by
  simp only [EffI.run, destroyZ, hf, hi, hs, noregen_o hf hr, Bool.false_or, Bool.false_eq_true, ite_false, ite_true]; exact repOff_plain g t hr

/-- 702.12b before 614.6: indestructible still stops it -/
theorem indestr_first (rz : Zone → Zone) (g : Game) (t : Nat) (o : GO)
    (hf : findBf g t = some o) (hi : o.p.has SB.Flag.indestr = true) :
    (EffI.destroy t rz).run g = g := by
  simp only [EffI.run, destroyZ, hf, hi, ite_true]

/-- 122.1h after a replacement that keeps the graveyard: finality still exiles -/
theorem finality_after (rz : Zone → Zone) (hr0 : rz .graveyard = .graveyard) (g : Game) (t : Nat) (o : GO)
    (hf : findBf g t = some o) (hi : o.p.has SB.Flag.indestr = false)
    (hs : o.p.ctrs.contains SB.CK.shield = false) (hr : ∀ x ∈ g.objs, x.rgn = []) (hfin : o.p.ctrs.contains SB.CK.finality = true) :
    (EffI.destroy t rz).run g = StickerClock.renewMoved g (moveBf g t .exile) := by
  simp only [EffI.run, destroyZ, hf, hi, hs, noregen_o hf hr, Bool.false_or, Bool.false_eq_true, ite_false]; have hm : SB.CK.finality ∈ o.p.ctrs := by simpa using hfin
  simp [finAfter, hr0, finZ, hm]

/-- the whole-effect rewrite: replZ with "graveyard -> exile" makes a destroy exile -/
theorem replZ_destroy (f : Nat → Zone → Zone) (t : Nat) (hf : f t .graveyard = .exile) (g : Game) (o : GO)
    (hb : findBf g t = some o) (hi : o.p.has SB.Flag.indestr = false)
    (hs : o.p.ctrs.contains SB.CK.shield = false) (hr : ∀ x ∈ g.objs, x.rgn = []) :
    ((EffI.destroy t).replZ f).run g = StickerClock.renewMoved g (moveBf g t .exile) := by
  simp only [EffI.replZ]; exact destroy_exiled _ (by simpa using hf) g t o hb hi hs hr

/-- no replacement: the R12 destroy exactly (GameMove.destroy) -/
theorem no_repl (g : Game) (t : Nat) :
    (EffI.destroy t).run g = StickerClock.renewMoved g (Gm.destroy g t) := destroyZ_id g t

end CR.ExileInstead

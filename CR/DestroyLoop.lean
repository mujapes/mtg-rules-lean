import CR.GameValidP3
/-!
# 701.8 destroy, 701.21 sacrifice, 702.12b, 122.1c/h in the game loop's effects

Before R12 the loop's only battlefield-leaving effect was `EffI.leave t z`, a raw zone move: a
"destroy" written as `.leave t .graveyard` ignored indestructible (702.12b), shield counters
(122.1c) and finality counters (122.1h), and sacrifice-as-a-cost (ward, 702.21a) ignored
finality. R12 adds `EffI.destroy` (= GameMove.destroy) and `EffI.sacrifice`, routes ward's
sacrifice part through `EffI.sacrifice`, and makes SBA deaths (Game.act) read finality via
`dieZ`. `.leave` stays the primitive for exile/bounce and "put into" effects that are not
destruction (701.8a vs 701.13a, 400.7).
All statements are about every game state.
-/
namespace CR.DestroyLoop
open CR CR.Gm CR.GameValid

/-- `.leave` is a plain move: no indestructible/shield check (why destroy needs its own effect) -/
theorem leave_is_move (g : Game) (t : Nat) :
    (EffI.leave t .graveyard).run g = StickerClock.renewMoved g (moveBf g t .graveyard) := by
  simp [EffI.run]

/-- 701.8a + 101.3: destroying something not on the battlefield does nothing -/
theorem destroy_gone (g : Game) (t : Nat) (h : findBf g t = none) : (EffI.destroy t).run g = g := by
  simp [EffI.run, destroyZ, h]

/-- 702.12b: an indestructible permanent is not destroyed; nothing changes -/
theorem destroy_indestr (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = true) : (EffI.destroy t).run g = g := by
  simp only [EffI.run, destroyZ, hf, hi, ite_true]

/-- W1: with no regeneration shield in the game, the destruction replacement is the shield counter alone -/
theorem repOff_plain (g : Game) (t : Nat) (hr : ∀ x ∈ g.objs, x.rgn = []) : repOff g t = shieldOff g t := by
  unfold repOff shieldOff; congr 1; apply List.map_congr_left; intro x hx; split
  · simp [destructionReplacement, shF, dRep, regAlive, hr x hx]
  · rfl

theorem noregen_o {g : Game} {t : Nat} {o : GO} (hf : findBf g t = some o) (hr : ∀ x ∈ g.objs, x.rgn = []) :
    regenerationShieldApplies g o = false := by
  simp [regenerationShieldApplies, regAlive, hr o (List.mem_of_find?_eq_some hf)]

/-- 122.1c: a shield counter replaces the destruction: one shield counter is removed instead -/
theorem destroy_shield (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = false) (hs : o.p.ctrs.contains SB.CK.shield = true) (hr : ∀ x ∈ g.objs, x.rgn = []) :
    (EffI.destroy t).run g = shieldOff g t := by
  simp only [EffI.run, destroyZ, hf, hi, hs, noregen_o hf hr, Bool.false_or, Bool.false_eq_true, ite_false, ite_true]
  exact repOff_plain g t hr

/-- 701.8a + 122.1h: otherwise it moves to its owner's graveyard, or to exile with finality -/
theorem destroy_moves (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = false) (hs : o.p.ctrs.contains SB.CK.shield = false) (hr : ∀ x ∈ g.objs, x.rgn = []) :
    (EffI.destroy t).run g = StickerClock.renewMoved g (moveBf g t (finZ o)) := by
  simp only [EffI.run, destroyZ_id, Gm.destroy, hf, hi, hs, noregen_o hf hr, Bool.false_or, Bool.false_eq_true, ite_false]

/-- 122.1h: a destroyed permanent with a finality counter is exiled -/
theorem destroy_finality (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = false) (hs : o.p.ctrs.contains SB.CK.shield = false) (hr : ∀ x ∈ g.objs, x.rgn = [])
    (hn : o.p.ctrs.contains SB.CK.finality = true) :
    (EffI.destroy t).run g = StickerClock.renewMoved g (moveBf g t .exile) := by
  have hn' : SB.CK.finality ∈ o.p.ctrs := by simpa using hn
  rw [destroy_moves g t o hf hi hs hr]; simp [finZ, hn']

/-- the shield replacement moves nothing: same objects (one counter fewer), no zone event,
no new object (the permanent stays the same object, 400.7 does not apply) -/
theorem shield_no_move (g : Game) (t : Nat) :
    (shieldOff g t).evs = g.evs ∧ (shieldOff g t).fresh = g.fresh ∧
      (shieldOff g t).objs.map (fun x => (x.p.id, x.zone)) = g.objs.map (fun x => (x.p.id, x.zone)) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [shieldOff, List.map_map]
  apply List.map_congr_left; intro x _; simp only [Function.comp]; split <;> rfl

/-- 701.21a + 122.1h: sacrifice ignores indestructible and shield counters: the permanent goes
to the graveyard, or to exile with a finality counter -/
theorem sacrifice_moves (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o) :
    (EffI.sacrifice t).run g = StickerClock.renewMoved g (moveBf g t (finZ o)) := by
  simp [EffI.run, sacZ_id, sacG, hf]

/-- 122.1h on state-based deaths: a dying permanent with a finality counter whose death no row replaces goes
to exile -/
theorem sba_finality (V : SB.G) (o : GO) (hb : onBf o = true) (hd : SB.dies V o.p = true) (hrg : V.dout o.p.id = 0)
    (hn : o.p.ctrs.contains SB.CK.finality = true) :
    ∃ o', Gm.act V o = some o' ∧ o'.zone = .exile := by
  refine ⟨{ o with zone := dieZ o, cvo := none, rgn := [], partOf := none, p := (leaveP o { o.p with ctrl := o.owner }).reborn }, by simp [Gm.act, hb, hd, hrg], ?_⟩
  simpa [dieZ] using hn

/-- without a finality counter an SBA death no row replaces goes to the graveyard -/
theorem sba_no_finality (V : SB.G) (o : GO) (hb : onBf o = true) (hd : SB.dies V o.p = true) (hrg : V.dout o.p.id = 0)
    (hn : o.p.ctrs.contains SB.CK.finality = false) :
    ∃ o', Gm.act V o = some o' ∧ o'.zone = .graveyard := by
  refine ⟨{ o with zone := dieZ o, cvo := none, rgn := [], partOf := none, p := (leaveP o { o.p with ctrl := o.owner }).reborn }, by simp [Gm.act, hb, hd, hrg], ?_⟩
  simpa [dieZ] using hn

/-- 614.6 on SBA deaths (R8: GO.dz deleted, the replacement is a row): a death the one step sends to exile,
hand, library or the command zone (outcome code 10 + zone) goes there, finality counter or not -/
theorem sba_replaced_kept (V : SB.G) (o : GO) (z : Zone) (hb : onBf o = true) (hd : SB.dies V o.p = true)
    (hz : z = .exile ∨ z = .hand ∨ z = .library ∨ z = .command) (hrg : V.dout o.p.id = 10 + ReplGame.zc z) :
    ∃ o', Gm.act V o = some o' ∧ o'.zone = z := by
  have h1 : (V.dout o.p.id == 1) = false := by rw [hrg]; cases z <;> rfl
  have h2 : (V.dout o.p.id == 2) = false := by rw [hrg]; cases z <;> rfl
  have h3 : (V.dout o.p.id == 3) = false := by rw [hrg]; cases z <;> rfl
  refine ⟨_, by simp only [Gm.act, hb, hd, if_true, h1, h2, h3, Bool.false_and, Bool.false_eq_true, if_false]; rfl, ?_⟩
  rw [hrg]; rcases hz with rfl | rfl | rfl | rfl <;> rfl

end CR.DestroyLoop

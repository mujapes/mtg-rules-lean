import CR.CovR96b
import CR.KwGraveCast
import CR.ClassGame
import CR.KwSpeed
import CR.KwSolved
import CR.SBAP3
/-!
# R101c: own theorems for restated rows (pool C)
-/
namespace CR.SplitR101c
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CovR96a

/-- 719.2a: a copy of a prototype spell keeps its alternative characteristics -/
theorem prototype_copy_alt (s : WG) (c : Option Nat) (o : GO) (hl : o.lay = Lay.prototype)
    (faceUp : downNow s.g o.p.id = false) :
    (CR.CopySpellLoop.copyObj s c o).alt = o.alt ∧ (CR.CopySpellLoop.copyObj s c o).lay = Lay.prototype ∧
    (CR.CopySpellLoop.copyObj s c o).altUp = o.altUp :=
  ⟨(copy_keeps_sets s c o faceUp).2.1, (copy_keeps_sets s c o faceUp).2.2.1.trans hl, (copy_keeps_sets s c o faceUp).2.2.2.2⟩

/-- 721.2b: a copy of an omen spell keeps its alternative characteristics -/
theorem omen_copy_alt (s : WG) (c : Option Nat) (o : GO) (hl : o.lay = Lay.omen)
    (faceUp : downNow s.g o.p.id = false) :
    (CR.CopySpellLoop.copyObj s c o).alt = o.alt ∧ (CR.CopySpellLoop.copyObj s c o).lay = Lay.omen ∧
    (CR.CopySpellLoop.copyObj s c o).altUp = o.altUp :=
  ⟨(copy_keeps_sets s c o faceUp).2.1, (copy_keeps_sets s c o faceUp).2.2.1.trans hl, (copy_keeps_sets s c o faceUp).2.2.2.2⟩

/-- 723.4: a preparation card can't be cast with its other set chosen -/
theorem prepare_only_normal (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.prepare) (k : Nat) (hk : s.cc.c.ps.s.g.faceCh j = k + 1) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) = s :=
  (CovR96b.prepare_never_alt R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn hl).1 k hk

/-- 702.81a: retrace allows the ordinary cost or an otherwise legal
alternative cost, with a land discarded in either case. -/
theorem retrace_cast_cost (R : Rules) (kw : Nat → Option KwGraveCast.GyKw) (hR : R.gyc = KwGraveCast.gycOf kw)
    (g : Game) (pl i nm : Nat) (hk : kw nm = some .retrace) (hu : gyUse R g pl i = true) (alt : Option Nat)
    (notReserved : mayhemChoiceOK R nm alt = true)
    (ordinary : extraGraveCastReserved g pl i alt = false)
    (automatic : graveCastChoice g pl i = none) :
    gyChoiceOK R g pl i nm alt = true :=
  KwGraveCast.cost_from_gy R kw hR g pl i nm (Or.inr hk) hu alt notReserved ordinary automatic

/-- 717.2d: a permanent with no level has level 1 -/
theorem no_level_is_one (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && onBf o) = some o) (h : ClassGame.lvls o.p = []) :
    ClassGame.levelG g t = 1 := by
  simp [ClassGame.levelG, hf, ClassGame.levelOf_none _ h]


/-- 702.186b: an ∞ ability is not activatable while the permanent is not harnessed -/
theorem inf_off_unharnessed (base extra : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat)
    (cs : List Nat) (o : GO) (hf : findBf c.ps.s.g src = some o) (hd : KwSaddled.hasD .harnessed o.p = false)
    (hk : (base o).length ≤ k) : activate (KwSolved.infAb base extra) m c pl src k cs = c :=
  KwSolved.act_gated_off .harnessed base extra m c pl src k cs o hf hd hk

/-- 704.5c: ten or more poison counters: the player loses -/
theorem poison_loses (p : SB.Pl) (hl : p.lost = false) (h : 10 ≤ p.poison) : SB.loses p = true := by
  simp [SB.loses, hl, h]

/-- 704.5s: a Saga at its final chapter with no chapter pending is put into the graveyard -/
theorem saga_final_dies (V : SB.G) (o : SB.Perm) (f : Nat) (hf : o.sagaFinal = some f) (hl : f ≤ o.lore)
    (hp : o.chapterPending = false) : SB.dies V o = true := by
  simp [SB.dies, hf, hl, hp]

/-- 704.5w: a non-Siege battle with defense 0 is put into its owner's graveyard -/
theorem battle_zero_dies (V : SB.G) (o : SB.Perm) (hd : o.defense = 0) (hn : o.battleNS = true) :
    SB.dies V o = true := by
  simp [SB.dies, hd, hn]

/-- 704.5h: a creature with toughness > 0 dealt deathtouch damage (and not indestructible) is destroyed -/
theorem deathtouch_destroyed (V : SB.G) (o : SB.Perm) (hc : o.isCreature = true) (ht : 0 < o.tough)
    (hdt : o.dt = true) (hi : o.has SB.Flag.indestr = false)
    (hn : V.nodest o.id = false) : SB.dies V o = true := by
  have : o.kw.testBit SB.Flag.indestr = false := hi
  simp [SB.dies, hc, ht, hdt, this, hn]

/-- 702.169a: a Case's solved ability can't be activated while it isn't solved -/
theorem solved_off_unsolved (base extra : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat)
    (cs : List Nat) (o : GO) (hf : findBf c.ps.s.g src = some o) (hd : KwSaddled.hasD .solved o.p = false)
    (hk : (base o).length ≤ k) : activate (KwSolved.solvedAb base extra) m c pl src k cs = c :=
  KwSolved.act_gated_off .solved base extra m c pl src k cs o hf hd hk

/-- 702.179b: a player with no speed record has no speed (and reads as 0) -/
theorem no_speed_until_set (g : Game) (pl : Nat) (h : KwSpeed.rowsOf g pl = []) :
    KwSpeed.speed? g pl = none ∧ KwSpeed.speedN g pl = 0 := by
  simp [KwSpeed.speed?, KwSpeed.speedN, h]

end CR.SplitR101c

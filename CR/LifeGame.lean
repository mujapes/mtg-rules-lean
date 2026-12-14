import CR.GameEff
import CR.ReplGame
import CR.TeamR104
/-!
# 119 Life on the real Game (GameEff primitives)

* 119.2 / 120.3a  damage dealt to a player makes that player lose that much life (and the loss
                  is a life-change event, so "whenever a player loses life" sees it, 119.9)
* 119.3  gaining / losing life adjusts the total by exactly that amount
* 119.5  "your life total becomes N": the player gains or loses the difference; that is a normal
         gain or loss event (setting to the same total is no event at all)
* 119.3 / 101.3  only that player's life changes
-/
namespace CR.LifeG
open CR CR.Gm CR.GameValid

/-- the life total of seat pl (0 for a seat that does not exist) -/
def lifeG (g : Game) (pl : Nat) : Int := match g.pls[pl]? with | some p => p.life | none => 0

theorem lifeG_setLife (g : Game) (pl : Nat) (d : Int) (h : pl < g.pls.length) :
    lifeG (setLife g pl d) pl = lifeG g pl + d := by
  simp [lifeG, setLife, List.getElem?_modify, List.getElem?_eq_getElem h]

theorem lifeG_setLife_other (g : Game) (pl q : Nat) (d : Int) (hq : q ≠ pl) :
    lifeG (setLife g pl d) q = lifeG g q := by
  simp only [lifeG, setLife, List.getElem?_modify]
  simp [Ne.symm hq]

/-- 119.3: gaining or losing d life changes the total by exactly d -/
theorem life_adjusts (src : Nat) (g : Game) (pl : Nat) (d : Int) (h : pl < g.pls.length) (hl : liveP g pl = true) :
    lifeG (prim src g (.life pl d)) pl = lifeG g pl + d := by
  by_cases hd : d = 0
  · subst hd; simp [prim]
  · rw [life_seated src g pl d hl]; simp only [hd, if_false]; exact lifeG_setLife g pl d h

/-- 119.3: nobody else's life changes -/
theorem life_other (src : Nat) (g : Game) (pl q : Nat) (d : Int) (hq : q ≠ pl) :
    lifeG (prim src g (.life pl d)) q = lifeG g q := by
  by_cases hd : d = 0
  · simp [prim, hd]
  · by_cases hv : liveP g pl
    · rw [life_seated src g pl d hv]; simp only [hd, if_false]; exact lifeG_setLife_other g pl q d hq
    · simp [prim, hv]

/-- 119.9: a non-zero gain or loss is exactly one life-change event -/
theorem life_event (src : Nat) (g : Game) (pl : Nat) (d : Int) (hd : d ≠ 0) (hl : liveP g pl = true) :
    (prim src g (.life pl d)).evs = g.evs ++ [.lifeChg pl d] := by
  simp [prim, hd, hl, setLife]

/-- 119.2 / 120.3a: n > 0 damage to a player: that much life is lost, as a damage event followed
by the life-loss event -/
theorem damage_loses_life (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) (hn : 0 < n)
    (h : pl < g.pls.length) (hl : liveP g pl = true) :
    lifeG (prim src g (.dmgPl pl n cmb)) pl = lifeG g pl - n ∧
    (prim src g (.dmgPl pl n cmb)).evs = g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] := by
  have hn' : n ≠ 0 := by omega
  refine ⟨?_, by simp [prim, hn', hl]⟩
  have := lifeG_setLife g pl (-(n : Int)) h
  have e := cdmPls_get g src pl n cmb (setLife g pl (-(n : Int))).pls pl
  have hx : lifeG (cdmRec g src pl n cmb (setLife g pl (-(n : Int)))) pl = lifeG (setLife g pl (-(n : Int))) pl := by
    simp only [lifeG, cdmRec_eq]
    cases h1 : (cdmPls g src pl n cmb (setLife g pl (-(n : Int))).pls)[pl]? <;>
      cases h2 : (setLife g pl (-(n : Int))).pls[pl]? <;> rw [h1, h2] at e <;> simp at e ⊢ <;> exact e.1
  rw [dmgPl_seated src g pl n cmb hl]; simp only [hn', if_false]
  rw [show lifeG { cdmRec g src pl n cmb (setLife g pl (-(n : Int))) with evs := g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] } pl
      = lifeG (cdmRec g src pl n cmb (setLife g pl (-(n : Int)))) pl from rfl, hx, this]
  omega

/-- 119.5: "pl's life total becomes n" -/
def setTo (src : Nat) (g : Game) (pl : Nat) (n : Int) : Game := prim src g (.life pl (n - lifeV g pl))

/-- 119.5: resolve the life change through the ordinary replacement pipeline. -/
def setToE (src pl : Nat) (n : Int) : EffI :=
  .look (fun g => ReplGame.i2s (n - lifeV g pl)) fun sign =>
    .look (fun g => (n - lifeV g pl).natAbs) fun amount =>
      .prims src [.life pl (ReplGame.si2 sign amount)]

theorem setToE_run (src pl : Nat) (n : Int) (g : Game) :
    (setToE src pl n).run g = setTo src g pl n := by
  simp [setToE, EffI.run, runPrims, setTo, ReplGame.si2_i2s]

theorem setTo_shared (src : Nat) (g : Game) (pl : Nat) (n : Int) :
    shared (setTo src g pl n) = shared g := by
  simp only [setTo, prim]
  split <;> rfl

/-- 119.5 and 810.9c: the visible total ends at the requested value when the
ordinary gain or loss is applied. -/
theorem setTo_total (src : Nat) (g : Game) (pl : Nat) (n : Int) (h : pl < g.pls.length) (hl : liveP g pl = true) :
    lifeV (setTo src g pl n) pl = n := by
  by_cases hd : n - lifeV g pl = 0
  · simpa [setTo, hd, prim] using (show lifeV g pl = n by omega)
  rw [lifeV, setTo_shared]
  split
  · rename_i hs
    have read : lifeV g pl = teamLife g pl := by simp [lifeV, hs]
    have step := TeamR104.life_shared (src := src) hl hd pl
    change teamLife (prim src g (.life pl (n - lifeV g pl))) pl = n
    rw [step, if_pos rfl]
    omega
  · rename_i hs
    have raw (s : Game) : lifeG s pl = (s.pls[pl]?.map (·.life)).getD 0 := by
      unfold lifeG
      cases s.pls[pl]? <;> rfl
    have read : lifeV g pl = lifeG g pl := by simp [lifeV, hs, raw]
    rw [← raw, setTo, life_adjusts src g pl _ h hl]
    omega

/-- 810.9c: setting a teammate’s life applies the delta to the shared total. -/
theorem setToE_team_total (src pl : Nat) (n : Int) (g : Game)
    (hs : shared g = true) (hl : liveP g pl = true) :
    teamLife ((setToE src pl n).run g) pl = n := by
  rw [setToE_run]
  simpa [lifeV, setTo_shared, hs] using setTo_total src g pl n (TeamR103.liveP_lt hl) hl

/-- 119.5: it is a gain (n above the total) or a loss (n below) of the difference: one ordinary
life-change event, so gain/loss triggers and replacements see it like any other -/
theorem setTo_event (src : Nat) (g : Game) (pl : Nat) (n : Int) (hn : n ≠ lifeV g pl) (hl : liveP g pl = true) :
    (setTo src g pl n).evs = g.evs ++ [.lifeChg pl (n - lifeV g pl)] :=
  life_event src g pl _ (by omega) hl

/-- 119.5: setting the total to what it already is: no gain, no loss, nothing happens -/
theorem setTo_same (src : Nat) (g : Game) (pl : Nat) : setTo src g pl (lifeV g pl) = g := by
  simp [setTo, prim]

theorem setTo_other (src : Nat) (g : Game) (pl q : Nat) (n : Int) (hq : q ≠ pl) :
    lifeG (setTo src g pl n) q = lifeG g q := life_other src g pl q _ hq

/-- 119.3 in sequence (608.2c): two changes add up -/
theorem life_twice (src : Nat) (g : Game) (pl : Nat) (a b : Int) (h : pl < g.pls.length) (hv : liveP g pl = true) :
    lifeG (prim src (prim src g (.life pl a)) (.life pl b)) pl = lifeG g pl + a + b := by
  have hl : pl < (prim src g (.life pl a)).pls.length := by
    by_cases ha : a = 0
    · simpa [prim, ha, hv] using h
    · simpa [prim, ha, hv, setLife] using h
  have hv' : liveP (prim src g (.life pl a)) pl = true := by
    by_cases ha : a = 0 <;> simp_all [prim, liveP, setLife, List.getElem?_modify]
  rw [life_adjusts src _ pl b hl hv', life_adjusts src g pl a h hv]

end CR.LifeG

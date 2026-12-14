import CR.GameValidP3
import CR.DmgLoop
set_option linter.deprecated false
/-!
# R77/R83 (GAPS 358 CLOSED): effects naming an unseated player, or a player who has left the game

800.4a: a player who left the game is gone; effects on them do nothing. Since R83 the loop's player
primitives (`Prim.dmgPl/life/poison`) and `EffI.draw` are gated by `Gm.liveP g pl` (pl seated and
not lost): otherwise no change and NO event (no phantom `dmgPl`/`lifeChg` a trigger could see).
For a live player they are the old ones (`Gm.dmgPl_seated`, `Gm.life_seated`, `Gm.poison_seated`,
`draw_seated` here). Turns are untouched (ruling F43: a departed player's turn still continues).
Non-vacuity: every hypothesis is about the one state g (pl out of range, or g.pls[pl]? = some p with
p.lost); a one-player game with a lost player satisfies them.
-/
namespace CR.UnseatedEff
open CR CR.Gm CR.GameValid

theorem liveP_oob (g : Game) (pl : Nat) (h : g.pls.length ≤ pl) : liveP g pl = false := by
  simp [liveP, List.getElem?_eq_none h]

theorem liveP_left (g : Game) (pl : Nat) (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = true) :
    liveP g pl = false := by
  simp [liveP, hp, hl]

/-- THEOREM: poison / life / damage for an unseated player: no change, no event -/
theorem prims_oob (src pl n : Nat) (d : Int) (cmb : Bool) (g : Game) (h : g.pls.length ≤ pl) :
    prim src g (.poison pl n) = g ∧ prim src g (.life pl d) = g ∧ prim src g (.dmgPl pl n cmb) = g := by
  have := player_dead src g pl n d cmb (liveP_oob g pl h)
  exact ⟨this.2.2, this.2.1, this.1⟩

/-- THEOREM (800.4a): the same for a player who has left the game (lost, still listed) -/
theorem prims_left (src pl n : Nat) (d : Int) (cmb : Bool) (g : Game) (p : SB.Pl)
    (hp : g.pls[pl]? = some p) (hl : p.lost = true) :
    prim src g (.poison pl n) = g ∧ prim src g (.life pl d) = g ∧ prim src g (.dmgPl pl n cmb) = g := by
  have := player_dead src g pl n d cmb (liveP_left g pl p hp hl)
  exact ⟨this.2.2, this.2.1, this.1⟩

/-- THEOREM: a draw for an unseated player: nothing at all (no draw, no drewEmpty, no event) -/
theorem draw_oob (pl : Nat) (g : Game) (h : g.pls.length ≤ pl) : (EffI.draw pl).run g = g := by
  simp [EffI.run, liveP_oob g pl h]

/-- THEOREM (800.4a): a draw for a departed player: nothing at all -/
theorem draw_left (pl : Nat) (g : Game) (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = true) :
    (EffI.draw pl).run g = g := by
  simp [EffI.run, liveP_left g pl p hp hl]

/-- a live player: the draw is the old one (121.1; empty library: drewEmpty) -/
theorem draw_seated (pl : Nat) (g : Game) (h : liveP g pl = true) (hl : g.objs.any (isZ .library pl) = false) :
    (EffI.draw pl).run g = drewG g pl := by
  simp [EffI.run, h, hl]


/-! ## R84 (GAPS 358 residual): infect / toxic poison and damage results go through the gate -/

/-- 800.4a + 120.3b: a poison result for an unseated or departed player changes nothing (no event) -/
theorem applyRes_poison_dead (src : Nat) (g : Game) (p n : Nat) (h : liveP g p = false) :
    applyRes src g (.poison p n) = g := by
  simp [applyRes, prim, h]

/-- for a live player a positive poison result adds those counters and stamps the kind -/
theorem applyRes_poison_seated (src : Nat) (g : Game) (p n : Nat) (h : liveP g p = true) :
    applyRes src g (.poison p n) = if n = 0 then g else
      stampSpecialCounter { g with pls := g.pls.modify p fun q => { q with poison := q.poison + n } } p .poison := by
  simp [applyRes, prim, h]

/-- 800.4a: damage (infect, toxic or plain, without lifelink) to a player who is not live: nothing at all -/
theorem dealDmg_dead (sp : SB.Perm) (ctl tox : Nat) (cmb : Bool) (kind) (g : Game) (p n : Nat)
    (hl : sp.has Flag.lifelink = false) (h : liveP g p = false) :
    dealDmg sp ctl tox cmb kind g (.pl p) n = g := by
  simp only [SB.Perm.has] at hl
  by_cases hn : n = 0 <;> by_cases hi : sp.has Flag.infect <;> by_cases ht : cmb = true ∧ 0 < tox <;>
    simp_all [dealDmg, results, applyRes, prim, SB.Perm.has] <;> split <;> simp_all [applyRes, prim]

/-- 800.4a on the replacement-aware loop path: damage to a player who is not live is not dealt (no
poison, no toxic, no lifelink gain, no event) -/
theorem primD_dead (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) (h : liveP g pl = false) :
    primD sp src g (.dmgPl pl n cmb) = g := by
  simp [primD, h]

end CR.UnseatedEff

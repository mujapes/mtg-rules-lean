import CR.GameValidP3
set_option linter.deprecated false
/-!
# 120.2 / 120.2b / 120.4 / 120.4b / 120.4c: damage dealt by an effect, in order (R77)

120.2b: an effect's damage names its source: the logged event carries `src`.
120.4b: damage is dealt first (the `dmgPl` event triggers see), 120.4c: then processed into its
result (life loss, the `lifeChg` event after it); the player's life drops by exactly the amount.
For an object (120.4c result = marked damage / counters, `hurt`), the `dmgObj` event names `src` too.
-/
namespace CR.DmgProcess
open CR CR.Gm CR.GameValid

/-- 120.2b + 120.4b/c: dealt (event with source) then processed (life change event), in that order -/
theorem dmgPl_events (src pl n : Nat) (cmb : Bool) (g : Game) (hn : n ≠ 0) (hl : liveP g pl = true) :
    (prim src g (.dmgPl pl n cmb)).evs = g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] := by
  simp [prim, hn, hl]

/-- 120.4c: the result of damage to a seated player is losing exactly that much life -/
theorem dmgPl_life (src pl n : Nat) (cmb : Bool) (g : Game) (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = false) :
    (prim src g (.dmgPl pl n cmb)).pls[pl]?.map (fun q => { q with cdm := p.cdm }) = some { p with life := p.life - n } := by
  by_cases hn : n = 0
  · subst hn; simp [prim, hp]
  · have e := cdmPls_get g src pl n cmb (g.pls.modify pl fun p => { p with life := p.life + -(n : Int) }) pl
    simp only [prim, hn, liveP, hp, hl, cdmRec_eq, setLife]; simp
    cases h : (cdmPls g src pl n cmb (g.pls.modify pl fun p => { p with life := p.life + -(n : Int) }))[pl]? with
    | none => rw [h] at e; simp [List.getElem?_modify, hp] at e
    | some q => rw [h] at e; simp [List.getElem?_modify, hp] at e; obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e; cases q; simp_all; omega

/-- 120.4: damage to a player changes no object -/
theorem dmgPl_objs (src pl n : Nat) (cmb : Bool) (g : Game) :
    (prim src g (.dmgPl pl n cmb)).objs = g.objs := by
  by_cases hn : n = 0 <;> by_cases hv : liveP g pl <;> simp [prim, hn, hv, setLife]

/-- 120.2b: damage an effect deals to an unshielded object is logged with its source -/
theorem dmgObj_event (src t n : Nat) (g : Game) (hn : n ≠ 0) (hd : dmgAt g t = true)
    (hs : shieldedAt g t = false) :
    (prim src g (.dmg t n)).evs = g.evs ++ [.dmgObj src t n] := by
  simp [prim, hn, hd, hs]

end CR.DmgProcess

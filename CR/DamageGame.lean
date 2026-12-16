import CR.GameEff
import CR.GameTurn
/-!
# 120.1 / 120.5 / 120.6 / 120.7 damage on the real Game

* 120.1 / 120.7  the object that deals damage is its source: the damage event names it
* 120.5  damage does not destroy: dealing damage moves no object (state-based actions may later)
* 120.6  damage marked on a permanent stays until the cleanup step: the untap step keeps it, and
         cleanup removes it from every permanent whatever its types are now
-/
namespace CR.DmgG
open CR CR.Gm

/-- 120.1 / 120.7: n > 0 damage from src to a permanent t on the battlefield is one event naming
src as its source (unless a shield counter prevents it, 122.1c: then no event, GameEff.dmg_shielded_noevent) -/
theorem source_named (src : Nat) (g : Game) (t n : Nat) (hn : n ≠ 0) (hp : dmgAt g t = true)
    (hs : shieldedAt g t = false) :
    (prim src g (.dmg t n)).evs = g.evs ++ damageObjectEvents g src t n := by
  simp [prim, hn, hp, hs]

/-- 120.5: damage destroys nothing: every object keeps its id and zone -/
theorem damage_no_destroy (src : Nat) (g : Game) (t n : Nat) :
    (prim src g (.dmg t n)).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) :=
  (prim_keeps_ids src g (.dmg t n)).1

/-- 120.3e: damage to a permanent that is not a planeswalker or battle is marked on it -/
theorem damage_marked (n : Nat) (p : SB.Perm) (hp : p.pw = false) (hs : p.siege = false) (hb : p.battleNS = false) :
    (hurt n p).damage = p.damage + n := by
  simp [hurt, damageMarks, hp, hs, hb]

/-- 120.6: the untap step does not remove marked damage -/
theorem untap_keeps_damage (ap : Nat) (o : GO) : (untapGO ap o).p.damage = o.p.damage := by
  unfold untapGO; split
  · split <;> simp [SB.Perm.clrF]
  · rfl

/-- 120.6: cleanup removes all marked damage from every permanent, creature or not -/
theorem cleanup_clears (o : GO) (h : onBf o = true) : (clearGO o).p.damage = 0 := by
  simp [clearGO, h, SB.Perm.clrF]

/-- 120.6: cleanup touches only permanents (other zones keep their record) -/
theorem cleanup_offbf (o : GO) (h : onBf o = false) : clearGO o = o := by
  simp [clearGO, h]

/-- 120.6 across a whole turn's untap step: every object's damage is unchanged -/
theorem untap_step_damage (ap : Nat) (g : Game) :
    (untapStepG ap g).objs.map (·.p.damage) = g.objs.map (·.p.damage) := by
  simp only [untapStepG, List.map_map]
  apply List.map_congr_left; intro o _
  exact untap_keeps_damage ap o

end CR.DmgG

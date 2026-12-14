import CR.GameValidP3
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R110: 613.7e on the machine's attach effect (EffI.attach -> attachG -> attachF)

`attach_new_ts`: when the effect attaches permanent a to t (legal, not already attached to t), a's
battlefield object now carries timestamp g.fresh, the game's fresh counter at that moment (the next
unused number: a new timestamp), and is attached to t.
-/
namespace CR.KwR110g
open CR CR.Gm CR.GameValid

theorem attach_new_ts (g : Game) (a t : Nat) (o h : GO) (ha : findBf g a = some o) (ht : findBf g t = some h)
    (hl : (attachLegal o h && !protFrom g h o.p && o.p.attached != some t) = true)
    (x : GO) (hx : x ∈ g.objs) (hid : x.p.id = a) (hz : x.zone = .battlefield) :
    { x with p := { x.p with attached := some t, ts := g.fresh, creatureOrBattle := x.p.creatureOrBattle && !x.p.reconf } }
      ∈ ((EffI.attach a t).run g).objs := by
  simp only [EffI.run, attachG, ha, ht, hl, if_true, attachStamped, onObj]
  exact List.mem_map.mpr ⟨x, hx, by simp [hid, hz, attachF]⟩

/-- 613.7e: the player-attachment effect writes its timestamp and advances the clock. -/
theorem attach_player_timestamp (g : Game) (a player : Nat) (aura : GO)
    (found : findBf g a = some aura) (isAura : aura.p.aura = true) (enchant : aura.p.enchK = 4)
    (eligible : player < g.pls.length) (newTarget : aura.p.attachedPl ≠ some player)
    (o : GO) (mem : o ∈ g.objs) (same : o.p.id = a) (zone : o.zone = .battlefield) :
    { o with p := { o.p with attachedPl := some player, attached := none, ts := g.fresh } } ∈
        ((EffI.attachP a player).run g).objs ∧
      ((EffI.attachP a player).run g).fresh = g.fresh + 1 := by
  refine ⟨?_, attachPG_fresh_of_legal g a player aura found isAura enchant eligible newTarget⟩
  simp [EffI.run, attachPG, found, isAura, enchant, eligible, newTarget, attachStamped, onObj, List.mem_map]
  exact ⟨o, mem, by simp [attachPF, same, zone]⟩

end CR.KwR110g

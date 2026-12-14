import CR.Game
/-!
# Turn-based actions on the combined game (502.3, 514.2)

* 502.3  untap step: the active player untaps all their permanents (Untap.lean has phasing
         and "doesn't untap"; here the plain rule on the full Game state)
* 514.2  cleanup step: all damage marked on permanents is removed (simultaneously) and
         "until end of turn" creature status (crew, Flag.eotCre) ends
* both are turn-based actions: no object moves, no new ids, no events (they don't use the stack)
-/
namespace CR.Gm

/-- 502.3 with 122.1d: a tapped permanent with a stun counter stays tapped and loses one stun
counter instead of untapping -/
def untapGO (ap : Nat) (o : GO) : GO :=
  if onBf o && o.p.ctrl == ap then
    (if o.p.tapped && o.p.ctrs.contains SB.CK.stun then
      { o with p := ({ o.p with ctrs := o.p.ctrs.erase SB.CK.stun }).clrF SB.Flag.sick }
    else { o with p := ({ o.p with tapped := false }).clrF SB.Flag.sick })
  else o

/-- 701.15a (R92): "until the next turn of" p: when p's turn begins, the goads p made end -/
def goadEnd (p : Nat) (g : Game) : Game := { g with goad := g.goad.filter (fun e => e.2.1 != p) }

/-- 500.1 (R92): what a new turn of ap starts over: lands played this turn (701.18a/305.2), the goads
ap made (701.15a), the blocked status of the last turn's combat (509.1h, 506.4) -/
def turnStartG (ap : Nat) (g : Game) : Game := { goadEnd ap g with tlands := 0, landSeats := [], blkd := [] }

/-- 502.3, at the start of ap's turn (R92: with the turn-start resets of turnStartG) -/
def untapStepG (ap : Nat) (g : Game) : Game :=
  { g with objs := g.objs.map (untapGO ap), tlands := 0, landSeats := [], goad := g.goad.filter (fun e => e.2.1 != ap), blkd := [] }

def clearGO (o : GO) : GO :=
  if onBf o then { o with p := SB.Perm.clrF { o.p with damage := 0, dt := false, creatureOrBattle := o.p.creatureOrBattle && !o.p.kw.testBit SB.Flag.eotCre, des := o.p.des.filter (· != .saddled) } SB.Flag.eotCre } else o   -- R30: 702.171b saddled ends at end of turn

/-- 514.2 -/
def cleanupG (g : Game) : Game := { g with objs := g.objs.map clearGO, teffs := g.teffs.filter (fun t => !t.2.2.2.2.2.1), pteffs := g.pteffs.filter (fun t => !t.2.2.2), kweffs := g.kweffs.filter (fun k => !k.dur.isEot), ceffs := g.ceffs.filter (fun c => !c.2.2.2), ctleffs := g.ctleffs.filter (fun c => !c.2.2.isEot), cleanups := g.cleanups + 1, tst := g.evs.length }   -- 514.2 (R30: the next events belong to the next turn, tst): "until end of turn" effects end

/-- 502.3: after the untap step, a permanent of the active player on the battlefield without a
stun counter is untapped -/
theorem ap_untapped (ap : Nat) (o : GO) (hb : onBf o = true) (hc : o.p.ctrl = ap)
    (hs : o.p.ctrs.contains SB.CK.stun = false) : (untapGO ap o).p.tapped = false := by
  unfold untapGO
  simp at hs; simp [hb, hc, hs]

/-- 122.1d: a tapped permanent of the active player with a stun counter stays tapped, and exactly
one stun counter is removed -/
theorem stun_stays (ap : Nat) (o : GO) (hb : onBf o = true) (hc : o.p.ctrl = ap)
    (ht : o.p.tapped = true) (hs : o.p.ctrs.contains SB.CK.stun = true) :
    (untapGO ap o).p.tapped = true ∧ (untapGO ap o).p.ctrs = o.p.ctrs.erase SB.CK.stun := by
  unfold untapGO
  simp at hs; simp [hb, hc, hs, ht]

/-- other players' permanents and other zones are untouched -/
theorem untap_others (ap : Nat) (o : GO) (h : o.p.ctrl ≠ ap) : untapGO ap o = o := by
  simp [untapGO, h]

/-- 514.2: after cleanup no permanent has damage marked -/
theorem cleanup_no_damage (g : Game) :
    ∀ o ∈ (cleanupG g).objs, onBf o = true → o.p.damage = 0 := by
  intro o ho hb
  simp only [cleanupG, List.mem_map] at ho
  obtain ⟨o0, _, rfl⟩ := ho
  unfold clearGO at *
  split <;> simp_all

/-- turn-based actions keep every object's id and zone and emit no events -/
theorem tba_keeps (ap : Nat) (g : Game) :
    (untapStepG ap g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (cleanupG g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (untapStepG ap g).evs = g.evs ∧ (cleanupG g).evs = g.evs := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;>
  · simp only [untapStepG, cleanupG, List.map_map]
    congr 1; funext o; simp only [Function.comp, untapGO, clearGO]; split <;> (try split) <;> rfl

/-- both are idempotent (the untap step when there are no stun counters: each stun counter makes
a difference, 122.1d) -/
theorem untap_idem (ap : Nat) (g : Game) (hs : ∀ o ∈ g.objs, o.p.ctrs.contains SB.CK.stun = false) :
    untapStepG ap (untapStepG ap g) = untapStepG ap g := by
  have e1 : (g.objs.map (untapGO ap)).map (untapGO ap) = g.objs.map (untapGO ap) := by
    rw [List.map_map]; apply List.map_congr_left; intro o ho
    have h0 := hs o ho
    simp only [Function.comp, untapGO]; split <;> simp_all [onBf]
    by_cases hb : o.p.kw.testBit SB.Flag.sick <;> simp [hb, Nat.testBit_xor]
  simp only [untapStepG, e1, List.filter_filter, Bool.and_self]

theorem cleanup_idem (g : Game) : (cleanupG (cleanupG g)).objs = (cleanupG g).objs := by
  simp only [cleanupG, List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp, clearGO]; split <;> simp_all [onBf]
  by_cases hb : o.p.kw.testBit SB.Flag.eotCre <;> simp [hb, Nat.testBit_xor]

end CR.Gm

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

def untapGO (ap : Nat) (o : GO) : GO :=
  if onBf o && o.p.ctrl == ap then { o with p := ({ o.p with tapped := false }).clrF SB.Flag.sick } else o

/-- 502.3 -/
def untapStepG (ap : Nat) (g : Game) : Game := { g with objs := g.objs.map (untapGO ap) }

def clearGO (o : GO) : GO :=
  if onBf o then { o with p := SB.Perm.clrF { o.p with damage := 0, dt := false, creatureOrBattle := o.p.creatureOrBattle && !o.p.kw.testBit SB.Flag.eotCre } SB.Flag.eotCre } else o

/-- 514.2 -/
def cleanupG (g : Game) : Game := { g with objs := g.objs.map clearGO, teffs := g.teffs.filter (fun t => !t.2.2.2.2.2.1), pteffs := g.pteffs.filter (fun t => !t.2.2.2), kweffs := g.kweffs.filter (fun k => !k.dur.isEot), ceffs := g.ceffs.filter (fun c => !c.2.2.2), ctleffs := g.ctleffs.filter (fun c => !c.2.2.isEot), cleanups := g.cleanups + 1 }   -- 514.2: "until end of turn" effects end

/-- after the untap step, no permanent of the active player on the battlefield is tapped -/
theorem ap_untapped (ap : Nat) (g : Game) :
    ∀ o ∈ (untapStepG ap g).objs, onBf o = true → o.p.ctrl = ap → o.p.tapped = false := by
  intro o ho hb hc
  simp only [untapStepG, List.mem_map] at ho
  obtain ⟨o0, _, rfl⟩ := ho
  unfold untapGO at *
  split <;> simp_all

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
    congr 1; funext o; simp only [Function.comp, untapGO, clearGO]; split <;> rfl

/-- both are idempotent -/
theorem untap_idem (ap : Nat) (g : Game) : untapStepG ap (untapStepG ap g) = untapStepG ap g := by
  simp only [untapStepG, List.map_map]; congr 1; apply List.map_congr_left; intro o _
  simp only [Function.comp, untapGO]; split <;> simp_all [onBf]
  by_cases hb : o.p.kw.testBit SB.Flag.sick <;> simp [hb, Nat.testBit_xor]

theorem cleanup_idem (g : Game) : (cleanupG (cleanupG g)).objs = (cleanupG g).objs := by
  simp only [cleanupG, List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp, clearGO]; split <;> simp_all [onBf]
  by_cases hb : o.p.kw.testBit SB.Flag.eotCre <;> simp [hb, Nat.testBit_xor]

end CR.Gm

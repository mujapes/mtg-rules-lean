import CR.Game
/-!
# The OLD per-characteristic layer passes (before the one pass, 12-11): kept for comparison only

Until 12-11 each characteristic had its own `LayerMap.pass` over one field (controller, keyword bits, keyword
parameters, colour), whose row selectors read the values the loop had last WRITTEN into the records. The loop no
longer reads these: Game.ctlLive / kw6 / kwP6 / colNow are projections of the one pass `UNow.uNow` (Game). Theorems
about these old passes are NOT on the loop.
-/
namespace CR.Gm
open CR.SB


/-- 613.1b + 613.7 + 613.3 + 613.8: o's controller NOW = the general map pass over every object's
controller: o's running control records (Game.ctleffs) lifted, plus the store's rank-2 rows, with
CDA-first and dependency; other objects start from their old-reader controller -/
def ctlLiveP (g : Game) (o : GO) : Nat :=
  LayerMap.pass (objIds g) (fun j => if j == o.p.id then ctlBase g o else
      match g.objs.find? (·.p.id == j) with | some x => ctlOld g x | none => 0)
    o.p.id (ctlEffs g o) (lsAllC g) o.p.id
/-- BRIDGE: with no rank-2 store rows, ctlLive is the old reader -/
theorem ctlLiveP_old (g : Game) (o : GO) (h : lsAllC g = []) : ctlLiveP g o = ctlOld g o := by
  unfold ctlLiveP; rw [h, LayerMap.pass_nil]
  simp only [beq_self_eq_true, if_true, chars, ctlEffs, ctl_order, ctl_fold, ctlOld, ctlBase]

/-- every value the layer-2 pass can produce is the base controller, o's stored controller, or a player
in the game (ctlIn): every record and row sets a player in the game or changes nothing -/
theorem ctlLiveP_cases (g : Game) (o : GO) (P : Nat → Prop) (hin : ∀ pl, ctlIn g pl = true → P pl)
    (ho : P o.p.ctrl) (hx : ∀ x ∈ g.objs, P x.p.ctrl) (h0 : P 0) : P (ctlLiveP g o) := by
  have hold : ∀ x : GO, P x.p.ctrl → P (ctlOld g x) := by
    intro x hxc; unfold ctlOld; split
    · rename_i e he
      have := List.mem_of_getLast? he
      simp only [List.mem_filter, Bool.and_eq_true] at this
      exact hin _ this.2.2
    · split
      · exact hin _ (by assumption)
      · exact hxc
  unfold ctlLiveP
  refine LayerMap.pass_inv P _ _ _ _ _ ?_ ?_ ?_ o.p.id
  · intro j; split
    · unfold ctlBase; split
      · exact hin _ (by assumption)
      · exact ho
    · split
      · rename_i x hf; exact hold x (hx x (List.mem_of_find?_eq_some hf))
      · exact h0
  · intro e he x _
    unfold ctlEffs at he
    obtain ⟨e0, h0', rfl⟩ := List.mem_map.1 he
    simp only [List.mem_filter, Bool.and_eq_true] at h0'
    exact hin _ h0'.2.2
  · intro r hr x hxp
    obtain ⟨row, _, hrow⟩ := List.mem_filterMap.1 hr
    unfold lsRowC at hrow; split at hrow
    · split at hrow
      · cases hrow; show P (if ctlIn g _ then _ else x); split
        · exact hin _ (by assumption)
        · exact hxp
      · cases hrow
    · cases hrow
/-- 613.1f layer 6 NOW, as the loop reads it (blocking, combat damage steps): the general pass over
EVERY object's keyword bits: o's own effects (designations, Game.kweffs) lifted with their timestamps and
the store's rank-6 rows, with real CDA-first (613.3) and real dependency (613.8); other objects start
from their pre-store value. Recomputed at every read, so nothing goes stale -/
def kw6P (g : Game) (o : GO) : Nat :=
  LayerMap.pass (objIds g) (fun j => if j == o.p.id then (l1 g o.p).kw else
      match g.objs.find? (·.p.id == j) with | some x => kwPre g x | none => 0)
    o.p.id (desEff o ++ kwEffsOf g o) (lsAll g 6 .ability) o.p.id

/-- BRIDGE: kw6 is the general map pass -/
theorem kw6P_eq (g : Game) (o : GO) : kw6P g o = LayerMap.pass (objIds g) (fun j => if j == o.p.id then (l1 g o.p).kw else
      match g.objs.find? (·.p.id == j) with | some x => kwPre g x | none => 0)
    o.p.id (desEff o ++ kwEffsOf g o) (lsAll g 6 .ability) o.p.id := rfl

/-- BRIDGE: with no rank-6 store rows, kw6 is the old reader over the layer-1 value -/
theorem kw6P_old (g : Game) (o : GO) (h : lsAll g 6 .ability = []) : kw6P g o = chars (l1 g o.p).kw (desEff o ++ kwEffsOf g o) := by
  rw [kw6P_eq, h, LayerMap.pass_nil]; simp
/-- 613.1f layer 6 NOW for parameterised keywords (landwalk types, protection qualities, ward
costs): the general map pass (613.3 CDA-first, 613.8 dependency) over o's own effects (Game.kweffs,
lifted with their timestamps) and the store's rank-12 rows. Designation grants carry no parameters -/
def kwP6P (g : Game) (o : GO) : List (Nat × Nat) :=
  LayerMap.pass (objIds g) (fun j => if j == o.p.id then kwpBase g o else
      match g.objs.find? (·.p.id == j) with | some x => chars (kwpBase g x) (kwPEffsOf g x) | none => [])
    o.p.id (kwPEffsOf g o) (lsAllP g) o.p.id

/-- BRIDGE: with no rank-12 store rows kwP6 is the old reader -/
theorem kwP6P_eq (g : Game) (o : GO) (h : lsAllP g = []) : kwP6P g o = chars (kwpBase g o) (kwPEffsOf g o) := by
  unfold kwP6P; rw [h, LayerMap.pass_nil]; simp

/-- 613.1e layer 5 NOW: the general map pass over every object's colour: s's own colour effects
(Game.ceffs) lifted, plus the store's rank-5 rows, with 613.3 CDA-first and 613.8 dependency -/
def colNowP (g : Game) (s : SB.Perm) : Nat :=
  LayerMap.pass (objIds g) (fun j => if j == s.id then (l1 g s).color else
      match g.objs.find? (·.p.id == j) with | some x => colOld g (l1 g x.p) | none => 0)
    s.id (colEffs g s) (lsAll g 5 .color) s.id

theorem colNowP_pre (g : Game) (s : SB.Perm) (h : lsAll g 5 .color = []) : colNowP g s = chars (l1 g s).color (colEffs g s) := by
  unfold colNowP; rw [h, LayerMap.pass_nil]; simp

end CR.Gm

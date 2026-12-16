import CR.KwImpendingLoop
import CR.GameValidAllP1

/-!
# 702.176a impending, fourth ability as card data through begT (R49, GAPS 340)

"At the beginning of your end step, if this permanent's impending cost was paid, remove a time
counter from it": the card row carries `impPat` as one of its triggered patterns; begT's step-begin
event fires it for the controller in that player's end step while it has a time counter; its effect
is `endE`. After N such end steps the loop's layer 4 is the old one (a creature again).
-/

namespace CR.Gm
open CR.GameValidAll

/-- the trigger pattern: beginning of the controller's end step, a time counter on it -/
def impPat : GPat := fun o e => match e with
  | .begin c a => c == stepCode .endStep && a == o.p.ctrl && decide (0 < timeN o)
  | _ => false

/-- THEOREM: any card whose k-th triggered pattern is impPat, on the battlefield with abilities and a time
counter, triggers (controller, (id, 2k+2)) when its controller's end step begins -/
theorem imp_trig_endstep (abil : GO → List GPat) (p : TurnPos) (s : WG) (o : GO) (k : Nat)
    (ho : o ∈ s.g.objs) (ha : hasAbil s.g o = true) (hk : (abil o)[k]? = some impPat) (hth : trigHas s.g o k = true)
    (hs : p.step = .endStep) (hc : p.active = o.p.ctrl) (ht : 0 < timeN o) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ (begT abil p s).pend := by
  have hl : k < (abil o).length := by
    rcases Nat.lt_or_ge k (abil o).length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hk
  simp only [begT, multT_none]
  apply List.mem_append_right
  apply List.mem_append_left
  simp only [collect, List.flatMap_cons]
  apply List.mem_append_left
  simp only [fires, lookIn, ite_self]
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
  simp only [sourceFires, triggerEventInRange, ite_self, ha, Bool.and_self, if_true]
  refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hl, ?_⟩)
  rw [hk]
  simp [impPat, hs, hc, ht, hth]

/-- THEOREM: N end steps of the trigger (N runs of the time-counter removal) take an impending
permanent entered with N counters back to the loop's printed layer 4 -/
theorem imp_after_n_endsteps (base) (g : Game) (o : GO) (n : Nat) (hn : timeN o = n) (hR : rowsT g = []) (hl : l1Hit g (subK n o.p.id o).p.id = false) :
    tyG base g (subK n o.p.id o) = tyD base ((apTE g ++ g.teffs).map teOf) g (subK n o.p.id o) :=
  imp_loop_creature_again base g _ (by rw [(subK_n o.p.id n o rfl).1, hn, Nat.sub_self]) hR hl

end CR.Gm

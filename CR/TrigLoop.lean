import CR.GameValidAllP2
/-!
# 603.2d / 603.2h on the real loop (R26, GAPS 332)

R26 hub edit: the loop's trigger collection `trigC` (GameValidAll, run after every accepted move with
`R.abil R.tmore R.tonce`) puts `trigNew` onto the waiting list: the abilities the move's events
trigger (`Gm.collect`), minus "only once each turn" instances (`Rules.tonce`) whose controller
already took the action this turn (the `Game.tdone` ledger, tagged with the turn's cleanup count,
written by the resolving effect), then multiplied by the extra-trigger effects in force
(`Rules.tmore g`, additive, CR/TrigMulti). The standalone rule statements of CR/TrigMulti now hold of
the loop's own list.

* 603.2  with no such effects the loop collects exactly what triggered (trigNew_plain)
* 603.2d each extra-trigger effect adds its own copies, decided from the original instance (trigNew_more_count)
* 603.2h an "only once each turn" instance whose action was taken this turn is not added (trigC_once_blocks)
* 603.2h it triggers as usual before the action (trigNew_once_open)
* 708.2a (R26) a face-down permanent has no abilities: its triggered abilities are not collected
         (GameTrig.hasAbil in fires; facedown_no_abil, fires_faceup)
-/
namespace CR.TrigLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 603.2: no multipliers and no once-each-turn abilities: the loop's new list is what triggered -/
theorem trigNew_plain (abil pre g evs) :
    trigNew abil (fun _ => []) (fun _ => false) pre g evs = collect abil pre g evs := by
  simp [trigNew, TrigMulti.more_none, TrigMulti.onceT]

/-- the new waiting list of the loop's trigger step: the old one, then trigNew (on the game after the
post-move marks, R33: 708.9 reveals, 712.11a) kept where the intervening if holds (603.4, R36), then the delayed triggers -/
theorem trigC_pend (abil fx once pre) (cc : CC) :
    ∃ rest, (trigC abil fx once pre cc).c.ps.s.pend =
      cc.c.ps.s.pend ++ ((trigNew abil fx once pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length))
        ((GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)).evs.drop pre.evs.length)).filter
          (fun w => cc.c.ps.s.wif w.ab (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length))) ++ rest) :=   -- R36: 603.4 filter
  ⟨_, rfl⟩

/-- 603.2h on the loop: an "only once each turn" instance whose controller took its action this
turn (ledger entry with this turn's tag) is never among the new waiting abilities -/
theorem trigNew_once_blocks (abil fx once pre g evs) (w : Waiting (Nat × Nat))
    (ho : once w.ab = true) (hd : tdoneG g w.ctrl w.ab = true) : w ∉ trigNew abil fx once pre g evs :=
  fun h => TrigMulti.onceT_blocks once (tdoneG g) _ w ho hd (TrigMulti.more_sub _ _ w h)

/-- 603.2h: ... before the action was taken this turn it is collected as usual -/
theorem trigNew_once_open (abil fx once pre g evs) (w : Waiting (Nat × Nat)) (hw : w ∈ collect abil pre g evs)
    (hd : tdoneG g w.ctrl w.ab = false) : w ∈ trigNew abil fx once pre g evs :=
  TrigMulti.more_keeps _ _ w (TrigMulti.onceT_keeps _ _ _ w hw (.inr hd))

/-- 603.2h: a ledger entry of an earlier turn (other cleanup tag) does not block -/
theorem tdone_old_turn (g : Game) (c : Nat) (ab : Nat × Nat) (h : ∀ e ∈ g.tdone, e.1 ≠ g.cleanups) :
    tdoneG g c ab = false := by
  simp only [tdoneG, List.any_eq_false]; intro e he; simp [h e he]

/-- 603.2d: with one extra-trigger effect f, one triggered instance w (not blocked) is put
f w + 1 times -/
theorem trigNew_more_single (abil once pre g evs) (f : Waiting (Nat × Nat) → Nat) (w : Waiting (Nat × Nat))
    (hc : collect abil pre g evs = [w]) (hk : once w.ab = false) :
    trigNew abil (fun _ => [f]) once pre g evs = List.replicate (f w + 1) w := by
  simp only [trigNew, hc, TrigMulti.onceT, List.filter_cons, hk, Bool.false_and, Bool.not_false, ite_true,
    List.filter_nil]
  exact TrigMulti.more_single f w

/-- 603.2d: effects are additive: the length of the new list is the triggered instances plus every
effect's extra count -/
theorem trigNew_length (abil fx once pre g evs) :
    (trigNew abil fx once pre g evs).length =
      ((TrigMulti.onceT once (tdoneG g) (collect abil pre g evs)).map (fun w => TrigMulti.extra (fx g) w + 1)).sum :=
  TrigMulti.more_length _ _


/-- 708.2a (R26, GAPS 315) on the one pass: a face-down object (no rank-13 row, no 305.7 loss) has no printed
triggered ability instance, so none of them is collected by the loop (the state the event looks in decides) -/
theorem facedown_no_abil (g : Game) (o : GO) (k : Nat) (h : g.down.any (·.1 == o.p.id) = true)
    (ha : (UNow.abilityLines g).filterMap (UNow.uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    trigHas g o k = false := by
  apply trigHas_none
  have hv := abF3_pass g o ha hl
  simp only [abF3, UNow.cvOf, Prod.mk.injEq] at hv
  rw [hv.1]; simp [downNow, h]

/-- 113 / 708.2a on the loop's trigger list: every ability-index trigger of the event's objects is an ability
instance the object HAS in the state the event looks in (trigHas: face up, not lost) -/
theorem fires_faceup (abil : GO → List GPat) (pre post : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ (lookIn pre post e).objs.flatMap (fun o => if hasAbil (lookIn pre post e) o then
      ((List.range (abil o).length).filterMap (fun k => match (abil o)[k]? with
        | some p => if trigHas (lookIn pre post e) o k && p o e then some ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ else none
        | none => none)) ++ grantFires (lookIn pre post e) o e else [])) :
    ∃ o ∈ (lookIn pre post e).objs, (∃ k, trigHas (lookIn pre post e) o k = true ∧ w = ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩) ∨
      w ∈ grantFires (lookIn pre post e) o e := by
  obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
  split at hw
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hw
      split at hk
      · split at hk
        · rename_i hc; cases hk; exact ⟨o, ho, Or.inl ⟨k, (by rw [Bool.and_eq_true] at hc; exact hc.1), rfl⟩⟩
        · cases hk
      · cases hk
    · exact ⟨o, ho, Or.inr hw⟩
  · simp at hw

end CR.TrigLoop

import CR.GameValidAllP4
import CR.KwTrigGen
/-!
# W3: triggered keywords and inherent triggers through the loop (collection and resolution)

Schemas over every game, rule set and loop state:
* `kt_trigC`: a table trigger produced by an event of a move is put into the waiting list by the
  loop's trigger step (trigC) unless it is "only once each turn" or its intervening-if (603.4) is false;
* `kt_begT`: a table trigger on a step-begin event (603.2b: "at the beginning of ...") is put into the
  waiting list as the step begins;
* `kt_resolves`: an entry with a table key resolves as `Rules.eff` of that key (the table effect, under the
  loop context effCtx), never as a mode/X/kicker variant, a ward or a cascade;
* `ifE`: an intervening-if (603.4) checked again on resolution: the effect does nothing when the
  condition is false then.
-/
namespace CR.KwTrigRes
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.KwTrigGen

/-- THEOREM (603.2, 603.3, 603.4): a table trigger (keyword or inherent) on an event e that the move
logged reaches the waiting list of the loop's trigger step, when it is not "only once each turn"
and its intervening-if holds right after the event -/
theorem kt_trigC (abil : GO → List GPat) (fx : Game → List (Waiting (Nat × Nat) → Nat)) (once : (Nat × Nat) → Bool)
    (pre : Game) (cc : CC) (e : Event) (w : Waiting (Nat × Nat))
    (he : e ∈ (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)).evs.drop pre.evs.length)
    (hw : w ∈ tabFires (lookIn pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) e) e)
    (ho : once w.ab = false) (hi : cc.c.ps.s.wif w.ab (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) = true) :
    w ∈ (trigC abil fx once pre cc).c.ps.s.pend := by
  have hf : w ∈ fires abil pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) e := by
    unfold fires sourceFires
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))
  let post := GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)
  have hc := trigNew_keeps abil fx once pre post (triggerEvents pre post) w
    (List.mem_flatMap.mpr ⟨e, triggerEvents_of_recent pre post e he, hf⟩) ho
  unfold trigC
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hc, hi⟩))

/-- THEOREM (603.2b, 503.1a-style "at the beginning of ..."): a table trigger on the step-begin event
is put into the waiting list as the step begins (unless only once each turn) -/
theorem kt_begT (abil : GO → List GPat) (p : TurnPos) (s : WG) (fx : Game → List (Waiting (Nat × Nat) → Nat))
    (once : (Nat × Nat) → Bool) (mo : List Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ tabFires s.g (Event.begin (stepCode p.step) p.active)) (ho : once w.ab = false) :
    w ∈ (begT abil p s fx once mo).pend := by
  have hf : w ∈ fires abil s.g s.g (Event.begin (stepCode p.step) p.active) := by
    unfold fires sourceFires
    have : lookIn s.g s.g (Event.begin (stepCode p.step) p.active) = s.g := by simp [lookIn]
    rw [this]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))
  have hc : w ∈ collect abil s.g s.g (Event.begin (stepCode p.step) p.active :: mo) :=
    List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., hf⟩
  unfold begT
  exact List.mem_append_right _ (TrigMulti.more_keeps _ _ w
    (TrigMulti.onceT_keeps _ _ _ w (List.mem_append_left _ hc) (.inl ho)))

/-- THEOREM (603.2, 702.1): an entry with a table key resolves as the rules' effect for that key
(Rules.eff: the table's effect, under the loop context effCtx), never as a spell's chosen mode/X/kicker
variant, a ward or a cascade -/
theorem kt_resolves (s : FC) (R : Rules) (k : Nat × Nat) (hk : isKT k = true) :
    effLoop s R k = protectSiegeDefeat s.cc.c.ps.s (replaceLoopEffect s k (PlayerControl.routeChoices (R.effCtx s.pos.active R.table.n k (R.eff k)))) := by
  have hc := (kt_not_other k hk).2.2.2
  have h0 := (kt_not_other k hk).1
  simp [effLoop, effLoop0, hc, spellEffects, fusedResolutionModes, isSpell, effChosen, h0]

/-- 603.4: an effect guarded by an intervening-if condition, checked again as it resolves -/
def ifE (c : Game → Bool) (e : EffI) : EffI := .look (fun g => if c g then 1 else 0) (fun b => if b = 1 then e else .prims 0 [])

/-- THEOREM (603.4): the guarded effect does exactly the effect when the condition holds on
resolution and nothing at all when it does not -/
theorem ifE_run (c : Game → Bool) (e : EffI) (g : Game) :
    (ifE c e).run g = if c g then e.run g else g := by
  unfold ifE; cases h : c g <;> simp [EffI.run, h, runPrims]

end CR.KwTrigRes

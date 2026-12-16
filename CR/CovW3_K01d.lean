import CR.CovW3_K01b
/-!
# W3 K01/K02: the end of combat step has no turn-based action (511.1); attack/block triggers happen only
# at the declarations (508.2a, 509.3f)
-/
namespace CR.CovW3_K01d
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (511.1, 703.4): entering the end of combat step does nothing to the game (no turn-based
action); with the advance, the active player then gets priority (CovW3_K01b.advance_enters) -/
theorem end_of_combat_no_tba (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .endCombat) :
    entW0 R X p s = s := by
  simp [entW0, h, enterP, enter, dnEnter, loreG, tbaG]

/-- 511.2: the end of combat trigger event is logged when that step begins. -/
theorem end_combat_logs_begin (R : Rules) (X : RCtx) (p : TurnPos) (s : WG)
    (ending : p.step = .endCombat) :
    (entW R X p s).g.evs = s.g.evs ++ [.begin (stepCode .endCombat) p.active] := by
  simp [entW, queueStateTriggers, begT, end_of_combat_no_tba R X p s ending, ending]

/-- A live one-shot delayed trigger for end of combat joins the waiting
abilities during step entry. -/
theorem end_combat_queues_delayed (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (d : DT)
    (ending : p.step = .endCombat) (registered : d ∈ s.dels) (live : d.alive s.g = true)
    (oneShot : d.dur = .once) (pattern : d.pat = beginsStep .endCombat)
    (extraTriggers : R.tmore = fun _ => []) (oncePerTurn : R.tonce = fun _ => false) :
    (⟨d.ctrl, (d.src, 2 * d.k + 2)⟩ : Waiting (Nat × Nat)) ∈ (entW R X p s).pend := by
  simp only [entW, end_of_combat_no_tba R X p s ending, queueStateTriggers, begT,
    extraTriggers, oncePerTurn, multT_none]
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨d, List.mem_filter.mpr ⟨registered, live⟩, ?_⟩
  simp [dfire, DT.lasting, oneShot, DDur.isOnce, pattern, ending, beginsStep]

/-- THEOREM (508.2a, 509.3f, 508.4): only the attack and block declarations log declaration events:
every other move (casting, resolving, the check, damage, ... and taking in creatures put onto the
battlefield attacking or blocking) logs none, so an ability that triggers on attacking or blocking
triggers only at the declaration, on the creature as it is then -/
theorem decl_only (m : CMove) (s0 s1 : CC)
    (hm : ∀ ap as, m ≠ .attackAt ap as) (ht : ∀ ap as, m ≠ .t (.attack ap as)) (hb : ∀ dp B, m ≠ .block dp B) :
    declEvs m s0 s1 = [] := by
  cases m with
  | t t => cases t with
    | attack ap as => exact absurd rfl (ht ap as)
    | _ => rfl
  | attackAt ap as => exact absurd rfl (hm ap as)
  | block dp B => exact absurd rfl (hb dp B)
  | _ => rfl

end CR.CovW3_K01d

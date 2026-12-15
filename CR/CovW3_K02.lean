import CR.GameValidStackP8
/-!
# W3 K02: creatures put onto the battlefield blocking (509.4, 506.3e) and reselecting what an
# attacker attacks (508.7) on the machine's combat state

W3b hub: an effect records (creature, attacker) in Game.joinBlk (509.4: the creature is put onto the
battlefield blocking that attacker) or (attacker, new target) in Game.reatk (508.7: reselect); every
move ends with the absorption (CMove.apply: prune (absorbM m ..)): attackers joining (absorbA), blocks
joining (absorbB, only when legal: joinBlkOK, 509.4a/506.3e) and, after any move but the 117.5 check,
reselections (absorbR, only when legal: reatkOK, 508.7c). None of them logs an event (the creature
never "blocked"; the attacker does not attack again).
-/
namespace CR.CovW3_K02
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- Queue an effect's proposed destination for the combat loop to validate. -/
def requestReselection (attacker : Nat) (target : ATgt) : EffI :=
  .book (fun g => { g with reatk := g.reatk ++ [(attacker, target)] })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem requestReselection_appends (g : Game) (attacker : Nat) (target : ATgt) :
    ((requestReselection attacker target).run g).reatk = g.reatk ++ [(attacker, target)] := rfl

private def enteredAs (g : Game) (old fresh : Nat) : Bool :=
  g.evs.any fun
    | .zone source destination _ .battlefield => source == old && destination == fresh
    | _ => false

private def queueEnteringBlock (old fresh attacker : Nat) (g : Game) : Game :=
  if enteredAs g old fresh then { g with joinBlk := g.joinBlk ++ [(fresh, attacker)] } else g

/-- Move the card onto the battlefield blocking the specified attacker.
Only the identity created by the move can join. The combat loop checks
that this object can enter blocking when it consumes the request. -/
def putBlocking (card attacker : Nat) : EffI :=
  .bind (.move card .battlefield) fun fresh =>
    .book (queueEnteringBlock card fresh attacker) (by
      intro game
      unfold queueEnteringBlock
      split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem putBlocking_records_new_identity (g : Game) (card attacker : Nat) (origin : Zone)
    (arrived : .zone card g.fresh origin .battlefield ∈ ((EffI.move card .battlefield).run g).evs) :
    ((putBlocking card attacker).run g).joinBlk =
      ((EffI.move card .battlefield).run g).joinBlk ++ [(g.fresh, attacker)] := by
  let moved := (EffI.move card .battlefield).run g
  have arrivedAs : enteredAs moved card g.fresh = true :=
    List.any_eq_true.mpr ⟨.zone card g.fresh origin .battlefield, arrived, by simp⟩
  change (queueEnteringBlock card g.fresh attacker moved).joinBlk = _
  simp [queueEnteringBlock, arrivedAs, moved]

/-- THEOREM (509.4, 509.4a, 506.3e): a creature put onto the battlefield blocking attacker a becomes a
blocking creature of a exactly when it is a creature on the battlefield, a is still attacking and its
controller is a defending player for a (the attacked player, the attacked planeswalker's controller,
the attacked battle's protector); blocks already there are kept -/
theorem joinBlk_blocks (s : CC) (e : Nat × Nat) (he : e ∈ s.c.ps.s.g.joinBlk.drop s.joinedB) :
    e ∈ (absorb s).blk ↔ e ∈ s.blk ∨ joinBlkOK (absorbA s) e = true := by
  show e ∈ s.blk ++ (s.c.ps.s.g.joinBlk.drop s.joinedB).filter (joinBlkOK (absorbA s)) ↔ _
  simp only [List.mem_append, List.mem_filter]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨he, h⟩

/-- A newly recorded block comes from a pending request, with a creature
controlled by the defending side and an attacker still in combat. -/
theorem new_block_has_defending_controller (s : CC) (e : Nat × Nat)
    (fresh : e ∉ s.blk) (blocking : e ∈ (absorb s).blk) :
    let joined := absorbA s
    let g := joined.c.ps.s.g
    e ∈ g.joinBlk.drop joined.joinedB ∧ onBfId g e.1 = true ∧ e.2 ∈ joined.atk ∧
      ∃ p defender, permOf g e.1 = some p ∧ p.hasType SB.CT.battle = false ∧
        defOf g joined.prot (joined.dfd e.2) = some defender ∧
        seatAllowed g defender p.ctrl = true := by
  rcases List.mem_append.mp blocking with old | added
  · exact (fresh old).elim
  · obtain ⟨pending, eligible⟩ := List.mem_filter.mp added
    let joined := absorbA s
    let g := joined.c.ps.s.g
    change joinBlkOK joined e = true at eligible
    simp only [joinBlkOK, Bool.and_eq_true, List.contains_iff_mem] at eligible
    refine ⟨pending, eligible.1.1, eligible.1.2, ?_⟩
    have controller := eligible.2
    change (permOf g e.1).any _ = true at controller
    cases perm : permOf g e.1 with
    | none => simp [perm] at controller
    | some p =>
      simp only [perm, Option.any_some, Bool.and_eq_true] at controller
      change (!p.hasType SB.CT.battle) = true ∧
        (defOf g joined.prot (joined.dfd e.2)).any (fun d => seatAllowed g d p.ctrl) = true at controller
      cases defending : defOf g joined.prot (joined.dfd e.2) with
      | none => simp [defending] at controller
      | some defender =>
        simp only [defending, Option.any_some] at controller
        exact ⟨p, defender, rfl, by simpa using controller.1, rfl, controller.2⟩

/-- THEOREM (509.4a, 506.3e): if the attacker is no longer attacking, or the creature's controller is
not a defending player for it, the creature (put onto the battlefield) is not a blocking creature -/
theorem joinBlk_refused (s : CC) (e : Nat × Nat) (hn : e ∉ s.blk) (hk : joinBlkOK (absorbA s) e = false) :
    e ∉ (absorb s).blk := by
  show e ∉ s.blk ++ (s.c.ps.s.g.joinBlk.drop s.joinedB).filter (joinBlkOK (absorbA s))
  simp only [List.mem_append, List.mem_filter, not_or]
  exact ⟨hn, fun h => by rw [hk] at h; exact Bool.false_ne_true h.2⟩

/-- THEOREM (509.4, 509.4b, 508.7a): taking in blocks and reselections logs nothing and changes no
game object: no "blocks" event (the creature never blocked), no attack event (no second attack); and
their legality reads only joinBlkOK / reatkOK, not the declarations' requirements and restrictions -/
theorem absorb_no_events (m : CMove) (s : CC) : (absorbM m s).c = s.c := rfl

/-- THEOREM (508.7a): a reselection does not remove the creature from combat (attackers and blocks unchanged) -/
theorem reselect_keeps_attacking (b : Bool) (s : CC) : (absorbR b s).atk = s.atk ∧ (absorbR b s).blk = s.blk := ⟨rfl, rfl⟩

/-- THEOREM (508.7c, 508.7b): an illegal reselection (not an opponent of the attacking player, not a
planeswalker an opponent controls or a battle an opponent protects, or the creature no longer
attacking) is not taken -/
theorem reselect_refused (s : CC) (e : Nat × ATgt) (hk : reatkOK s e = false) :
    e ∉ (s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s) := by
  intro h; rw [(List.mem_filter.mp h).2] at hk; cases hk

/-- THEOREM (508.7): what the creature attacks after the move is its latest legal reselection -/
theorem reselect_dfd (s : CC) (a : Nat) (t : ATgt)
    (hf : ((s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s)).reverse.find? (·.1 == a) = some (a, t)) :
    (absorbR true s).dfd a = t := by
  show (match ((s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s)).reverse.find? (·.1 == a) with
    | some e => e.2 | none => s.dfd a) = t
  rw [hf]

/-- Taking a legal pending request changes the destination while
preserving the attack and block assignments and the entire game state. -/
theorem legal_reselection_preserves_combat_assignments (s : CC) (id : Nat) (target : ATgt)
    (selected : ((s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s)).reverse.find?
      (·.1 == id) = some (id, target)) :
    let next := absorbR true s
    next.dfd id = target ∧ next.atk = s.atk ∧ next.blk = s.blk ∧ next.c = s.c := by
  exact ⟨reselect_dfd s id target selected, rfl, rfl, rfl⟩

/-- A legal request determines the recorded target when every later
request for that attacker is ineligible. -/
theorem latest_legal_reselection_wins (s : CC) (id : Nat) (target : ATgt)
    (earlier later : List (Nat × ATgt))
    (queue : s.c.ps.s.g.reatk.drop s.joinedR = earlier ++ (id, target) :: later)
    (legal : reatkOK s (id, target) = true)
    (laterIllegal : ∀ e ∈ later, e.1 = id → reatkOK s e = false) :
    (absorbR true s).dfd id = target := by
  apply reselect_dfd
  have noLater : ((later.filter (reatkOK s)).reverse.find? (·.1 == id)) = none := by
    apply List.find?_eq_none.mpr
    intro e present selected
    obtain ⟨pending, eligible⟩ := List.mem_filter.mp (List.mem_reverse.mp present)
    rw [laterIllegal e pending (beq_iff_eq.mp selected)] at eligible
    exact Bool.false_ne_true eligible
  simp [queue, List.filter_append, legal, List.reverse_cons, List.find?_append, noLater]

/-- An effect's new request supplies the destination when it passes the
live checks. Previously queued requests retain their ordering. -/
theorem legal_effect_reselection_recorded (s : CC) (id : Nat) (target : ATgt)
    (cursor : s.joinedR ≤ s.c.ps.s.g.reatk.length) :
    let g := (requestReselection id target).run s.c.ps.s.g
    let queued := { s with c := setGame g s.c }
    reatkOK queued (id, target) = true → (absorbR true queued).dfd id = target := by
  intro g queued legal
  refine latest_legal_reselection_wins queued id target
    (s.c.ps.s.g.reatk.drop s.joinedR) [] ?_ legal ?_
  · change (g.reatk.drop s.joinedR) = _
    exact List.drop_append_of_le_length cursor
  · simp

/-- THEOREM (508.7): with no legal reselection for a, what it attacks is unchanged -/
theorem reselect_none (s : CC) (a : Nat)
    (hn : ∀ e ∈ (s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s), e.1 ≠ a) :
    (absorbR true s).dfd a = s.dfd a := by
  show (match ((s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s)).reverse.find? (·.1 == a) with
    | some e => e.2 | none => s.dfd a) = _
  rw [List.find?_eq_none.mpr (fun e he => by simpa using hn e (List.mem_reverse.mp he))]

/-- An illegal request queued by an effect leaves the result of
processing earlier requests unchanged. -/
theorem illegal_effect_reselection_keeps_earlier_result (s : CC) (id : Nat) (target : ATgt)
    (cursor : s.joinedR ≤ s.c.ps.s.g.reatk.length) :
    let g := (requestReselection id target).run s.c.ps.s.g
    let queued := { s with c := setGame g s.c }
    reatkOK queued (id, target) = false → (absorbR true queued).dfd = (absorbR true s).dfd := by
  intro g queued illegal
  have pending : queued.c.ps.s.g.reatk.drop queued.joinedR =
      s.c.ps.s.g.reatk.drop s.joinedR ++ [(id, target)] := by
    exact List.drop_append_of_le_length cursor
  have unchanged : reatkOK queued = reatkOK s := rfl
  have eligible : (queued.c.ps.s.g.reatk.drop queued.joinedR).filter (reatkOK queued) =
      (s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s) := by
    rw [pending, List.filter_append]
    rw [unchanged] at illegal
    simp [unchanged, illegal]
  simp only [absorbR, ite_true, eligible]
  rfl

/-- A change to the recorded destination comes from the latest matching
request in the eligible pending reselections. -/
theorem changed_destination_has_legal_reselection (s : CC) (id : Nat)
    (changed : (absorbR true s).dfd id ≠ s.dfd id) :
    let request := (id, (absorbR true s).dfd id)
    request ∈ s.c.ps.s.g.reatk.drop s.joinedR ∧
      reatkOK s request = true ∧ id ∈ s.atk := by
  let eligible := (s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s)
  cases found : eligible.reverse.find? (·.1 == id) with
  | none =>
    apply (changed ?_).elim
    change (match eligible.reverse.find? (·.1 == id) with
      | some entry => entry.2 | none => s.dfd id) = s.dfd id
    rw [found]
  | some entry =>
    have selectedId : (entry.1 == id) = true :=
      List.find?_some (p := fun (e : Nat × ATgt) => e.1 == id) found
    obtain ⟨source, target⟩ := entry
    have same : source = id := beq_iff_eq.mp selectedId
    subst source
    have recorded := reselect_dfd s id target found
    have present := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    obtain ⟨pending, legal⟩ := List.mem_filter.mp present
    have attacking := legal
    simp only [reatkOK, Bool.and_eq_true, List.contains_iff_mem] at attacking
    dsimp only
    rw [recorded]
    exact ⟨pending, legal, attacking.1⟩

/-- The new destination of a reselected attack has a live opposing defender. -/
theorem reselected_destination_has_opposing_defender (s : CC) (id : Nat)
    (changed : (absorbR true s).dfd id ≠ s.dfd id) :
    let g := s.c.ps.s.g
    ∃ defender, defOf g s.prot ((absorbR true s).dfd id) = some defender ∧
      opposingTeam g s.c.ps.active defender = true ∧ liveP g defender = true ∧
      defender < g.pls.length := by
  obtain ⟨_, legal, _⟩ := changed_destination_has_legal_reselection s id changed
  simp only [reatkOK, atkTgtOK, Bool.and_eq_true] at legal
  have eligible := legal.2.1.2
  cases defended : defOf s.c.ps.s.g s.prot ((absorbR true s).dfd id) with
  | none => simp [defended] at eligible
  | some defender =>
    simp only [defended, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at eligible
    exact ⟨defender, defended, eligible.1.1, eligible.1.2, eligible.2⟩

/-- When the attack is redirected to a player, that player is the
live opposing defender. -/
theorem reselected_player_is_opposing_defender (s : CC) (id player : Nat)
    (changed : (absorbR true s).dfd id ≠ s.dfd id)
    (target : (absorbR true s).dfd id = .pl player) :
    let g := s.c.ps.s.g
    opposingTeam g s.c.ps.active player = true ∧ liveP g player = true ∧
      player < g.pls.length := by
  obtain ⟨defender, defending, opposing, live, seated⟩ :=
    reselected_destination_has_opposing_defender s id changed
  have same : player = defender := by simpa [target, defOf] using defending
  subst defender
  exact ⟨opposing, live, seated⟩

/-- If the current target and every eligible pending reselection use
the chosen defender, absorbing requests preserves that defender. -/
theorem reselect_preserves_chosen_defender_of_eligible_requests (s : CC) (id defender : Nat)
    (current : defOf s.c.ps.s.g s.prot (s.dfd id) = some defender)
    (pending : ∀ target, (id, target) ∈ s.c.ps.s.g.reatk.drop s.joinedR →
      reatkOK s (id, target) = true → defOf s.c.ps.s.g s.prot target = some defender) :
    defOf s.c.ps.s.g s.prot ((absorbR true s).dfd id) = some defender := by
  by_cases same : (absorbR true s).dfd id = s.dfd id
  · rwa [same]
  · obtain ⟨queued, eligible, _⟩ := changed_destination_has_legal_reselection s id same
    exact pending _ queued eligible

/-- A recorded change in single-defender combat still attacks the chosen
player or an object that player currently controls or protects. -/
theorem changed_destination_uses_chosen_defender (s : CC) (id defender : Nat)
    (chosen : s.chosenCombatDefender = some defender)
    (changed : (absorbR true s).dfd id ≠ s.dfd id) :
    defOf s.c.ps.s.g s.prot ((absorbR true s).dfd id) = some defender := by
  obtain ⟨_, eligible, _⟩ := changed_destination_has_legal_reselection s id changed
  simp only [reatkOK, Bool.and_eq_true] at eligible
  simpa [reselectionMatchesChosenDefender, chosen] using eligible.2.2.2

/-- The selected eligible request determines whether reselection retains
the current defender. With no matching request the defender is retained. -/
theorem reselect_keeps_defender_iff (s : CC) (id : Nat) :
    let g := s.c.ps.s.g
    let eligible := (g.reatk.drop s.joinedR).filter (reatkOK s)
    defOf g s.prot ((absorbR true s).dfd id) = defOf g s.prot (s.dfd id) ↔
      match eligible.reverse.find? (·.1 == id) with
      | none => True
      | some entry => defOf g s.prot entry.2 = defOf g s.prot (s.dfd id) := by
  dsimp only
  unfold absorbR
  dsimp only
  cases selected : ((s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s)).reverse.find? (·.1 == id) <;> simp [selected]

/-- Reselecting a planeswalker uses its current controller as the defender. -/
theorem reselected_planeswalker_has_opposing_controller (s : CC) (id walker : Nat)
    (changed : (absorbR true s).dfd id ≠ s.dfd id)
    (target : (absorbR true s).dfd id = .pw walker) :
    let g := s.c.ps.s.g
    ∃ p, permOf g walker = some p ∧ p.pw = true ∧
      opposingTeam g s.c.ps.active p.ctrl = true ∧ liveP g p.ctrl = true ∧
      p.ctrl < g.pls.length := by
  obtain ⟨_, legal, _⟩ := changed_destination_has_legal_reselection s id changed
  rw [target] at legal
  simp only [reatkOK, atkTgtOK, defOf, Bool.and_eq_true] at legal
  cases permanent : permOf s.c.ps.s.g walker with
  | none => simp [permanent] at legal
  | some p =>
    simp only [permanent, Option.map_some, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq] at legal
    exact ⟨p, permanent, legal.2.1.1, legal.2.1.2.1.1, legal.2.1.2.1.2, legal.2.1.2.2⟩

/-- Reselecting a battle requires a current battle permanent and a live
opposing protector. The permanent and protector are separate witnesses. -/
theorem reselected_battle_has_permanent_and_protector (s : CC) (id battle : Nat)
    (changed : (absorbR true s).dfd id ≠ s.dfd id)
    (target : (absorbR true s).dfd id = .battle battle) :
    let g := s.c.ps.s.g
    (∃ p, permOf g battle = some p ∧ p.hasType SB.CT.battle = true) ∧
    ∃ protector, protNow g s.prot battle = some protector ∧
      opposingTeam g s.c.ps.active protector = true ∧ liveP g protector = true ∧
      protector < g.pls.length := by
  obtain ⟨_, legal, _⟩ := changed_destination_has_legal_reselection s id changed
  rw [target] at legal
  simp only [reatkOK, atkTgtOK, Bool.and_eq_true] at legal
  refine ⟨?_, ?_⟩
  · have present := legal.2.1.1
    cases permanent : permOf s.c.ps.s.g battle with
    | none => simp [permanent] at present
    | some p => exact ⟨p, rfl, by simpa [permanent] using present⟩
  · have defender := reselected_destination_has_opposing_defender s id changed
    simpa [target, defOf] using defender

/-- Once reselections have been absorbed, the same queue has no pending
requests to apply again. -/
theorem reselect_consumes_pending_requests (s : CC) :
    let next := absorbR true s
    next.c.ps.s.g.reatk.drop next.joinedR = [] ∧ absorbR true next = next := by
  dsimp [absorbR]
  simp

/-- A combat move with an exhausted reselection queue has the same
absorption result as a move that only processes entry into combat. -/
theorem move_absorbs_only_entries_when_reselections_exhausted (m : CMove) (s : CC)
    (exhausted : s.joinedR = s.c.ps.s.g.reatk.length) :
    absorbM m s = absorb s := by
  have joinedExhausted : (absorb s).joinedR = (absorb s).c.ps.s.g.reatk.length := exhausted
  cases check : isChk m
  · simp [absorbM, check, absorbR, joinedExhausted]
    exact
      congrArg (fun offset => { absorb s with joinedR := offset }) joinedExhausted.symm
  · simp [absorbM, check, absorbR]

/-- The priority check leaves pending reselections for the next move. -/
theorem priority_check_keeps_pending_reselections (m : CMove) (s : CC)
    (check : isChk m = true) :
    (absorbM m s).joinedR = s.joinedR ∧
      (absorbM m s).c.ps.s.g.reatk.drop (absorbM m s).joinedR =
        s.c.ps.s.g.reatk.drop s.joinedR := by
  simp [absorbM, check, absorbR, absorb, absorbA, absorbB]

/-- THEOREM (509.4, 508.7 on the loop): after any move but a check, the move's absorption is the
reselection step over the attackers and blocks joined -/
theorem move_absorbs (m : CMove) (hm : isChk m = false) (s : CC) : absorbM m s = absorbR true (absorb s) := by
  simp [absorbM, hm]

/-- A freshly queued effect is considered after attackers and blocks
have joined, so target legality reads the resulting combat state. -/
theorem move_records_legal_effect_reselection (m : CMove) (s : CC) (id : Nat) (target : ATgt)
    (processes : isChk m = false) (cursor : s.joinedR ≤ s.c.ps.s.g.reatk.length) :
    let g := (requestReselection id target).run s.c.ps.s.g
    let queued := { s with c := setGame g s.c }
    reatkOK (absorb queued) (id, target) = true → (absorbM m queued).dfd id = target := by
  intro g queued legal
  rw [move_absorbs m processes queued]
  refine latest_legal_reselection_wins (absorb queued) id target
    (s.c.ps.s.g.reatk.drop s.joinedR) [] ?_ legal ?_
  · change g.reatk.drop s.joinedR = _
    exact List.drop_append_of_le_length cursor
  · simp

/-- On a move that processes reselections, the defender check uses the
combat state after new attackers and blocks have entered combat. -/
theorem move_reselect_keeps_defender_iff (m : CMove) (s : CC) (id : Nat)
    (processes : isChk m = false) :
    let joined := absorb s
    let g := joined.c.ps.s.g
    let eligible := (g.reatk.drop joined.joinedR).filter (reatkOK joined)
    defOf g joined.prot ((absorbM m s).dfd id) = defOf g joined.prot (joined.dfd id) ↔
      match eligible.reverse.find? (·.1 == id) with
      | none => True
      | some entry => defOf g joined.prot entry.2 = defOf g joined.prot (joined.dfd id) := by
  rw [move_absorbs m processes s]
  exact reselect_keeps_defender_iff (absorb s) id

end CR.CovW3_K02

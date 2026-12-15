import CR.EnterAttacking
/-!
# 506.3a-c / 506.3f: put onto the battlefield attacking, but never an attacking creature (R21)

R21 hub edit (GameValidStackP7.absorb): a Game.joinAtk entry joins combat only when `joinOK` holds.
Before R21 any creature on the battlefield named by an entry joined, whoever controlled it and
whatever it was told to attack. Proved here on the loop's combat state for all states:
* 506.3a/508.4c  a noncreature permanent never joins (no creature on the battlefield)
* 506.3b         a creature controlled by a player other than the attacking (active) player never joins
* 506.3c         a creature told to attack a player who has left the game, or a planeswalker /
                 battle that is not (or no longer) one on the battlefield, never joins
* 506.3f         a permanent that is also a battle never joins
In each case the permanent has still entered the battlefield (the entry itself is untouched).
-/
namespace CR.JoinCombat
open CR CR.Gm CR.GameValid CR.GameValidStack

private theorem eraseDupsLoop_nodup (ids seen : List Nat) (unique : seen.Nodup) :
    (List.eraseDupsBy.loop (· == ·) ids seen).Nodup := by
  induction ids generalizing seen with
  | nil =>
    rw [List.eraseDupsBy.loop]
    exact List.pairwise_reverse.mpr (unique.imp (fun different => Ne.symm different))
  | cons id ids ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact ih seen unique
    · rename_i missing
      apply ih
      refine List.nodup_cons.mpr ⟨?_, unique⟩
      intro present
      exact List.any_eq_false.mp missing id present (by simp)

/-- New requests do not duplicate existing attackers or each other. -/
theorem absorb_preserves_unique_attackers (s : CC) (unique : s.atk.Nodup) :
    (absorb s).atk.Nodup := by
  unfold absorb absorbA absorbB
  dsimp only
  rw [List.nodup_append]
  refine ⟨unique, eraseDupsLoop_nodup _ [] List.nodup_nil, ?_⟩
  intro old already new added equal
  subst new
  obtain ⟨entry, pending, source⟩ := List.mem_map.mp (List.mem_eraseDups.mp added)
  simp only [List.mem_filter, List.mem_eraseDups, Bool.and_eq_true] at pending
  simpa [source, already] using pending.2.2

/-- Every new attacker has a pending request that passed the live join checks. -/
theorem new_attacker_has_eligible_request (s : CC) (id : Nat)
    (fresh : id ∉ s.atk) (attacking : id ∈ (absorb s).atk) :
    ∃ entry ∈ s.c.ps.s.g.joinAtk.drop s.joined,
      entry.1 = id ∧ joinOK s.c.ps.s.g s.c.ps.active entry s.joined s.prot = true := by
  rcases List.mem_append.mp attacking with previous | joined
  · exact (fresh previous).elim
  · obtain ⟨entry, pending, source⟩ := List.mem_map.mp (List.mem_eraseDups.mp joined)
    simp only [List.mem_filter, List.mem_eraseDups, Bool.and_eq_true] at pending
    exact ⟨entry, pending.1, source, pending.2.1⟩

/-- A pending request that passes the current checks adds its creature
if it is not already attacking. -/
theorem eligible_request_adds_attacker (s : CC) (entry : Nat × Nat × Nat)
    (fresh : entry.1 ∉ s.atk) (pending : entry ∈ s.c.ps.s.g.joinAtk.drop s.joined)
    (eligible : joinOK s.c.ps.s.g s.c.ps.active entry s.joined s.prot = true) :
    entry.1 ∈ (absorb s).atk := by
  apply List.mem_append_right
  apply List.mem_eraseDups.mpr
  apply List.mem_map.mpr
  refine ⟨entry, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr pending, ?_⟩, rfl⟩
  simp [eligible, fresh]

/-- A join request leaves an existing attacker's destination unchanged. -/
theorem absorb_keeps_existing_destination (s : CC) (id : Nat) (attacking : id ∈ s.atk) :
    (absorb s).dfd id = s.dfd id := by
  let g := s.c.ps.s.g
  let requests := ((g.joinAtk.drop s.joined).eraseDups).filter fun entry =>
    joinOK g s.c.ps.active entry s.joined s.prot && !s.atk.contains entry.1
  have noneFound : requests.find? (·.1 == id) = none := by
    apply List.find?_eq_none.mpr
    intro entry present selected
    have source := beq_iff_eq.mp selected
    simp only [requests, List.mem_filter, List.mem_eraseDups, Bool.and_eq_true] at present
    simpa [source, attacking] using present.2.2
  change (match requests.find? (·.1 == id) with
    | some entry => currentJoinDestination g (joinDestination entry.2)
    | none => s.dfd id) = _
  rw [noneFound]

/-- A new attacker's recorded destination is the current destination of
the eligible request selected by combat absorption. -/
theorem new_attacker_has_recorded_destination (s : CC) (id : Nat)
    (fresh : id ∉ s.atk) (attacking : id ∈ (absorb s).atk) :
    ∃ entry ∈ s.c.ps.s.g.joinAtk.drop s.joined,
      entry.1 = id ∧ joinOK s.c.ps.s.g s.c.ps.active entry s.joined s.prot = true ∧
      (absorb s).dfd id = currentJoinDestination s.c.ps.s.g (joinDestination entry.2) := by
  let g := s.c.ps.s.g
  let requests := ((g.joinAtk.drop s.joined).eraseDups).filter fun entry =>
    joinOK g s.c.ps.active entry s.joined s.prot && !s.atk.contains entry.1
  obtain ⟨witness, pending, source, eligible⟩ :=
    new_attacker_has_eligible_request s id fresh attacking
  have present : witness ∈ requests := by
    simp [requests, g, pending, source, eligible, fresh]
  cases found : requests.find? (·.1 == id) with
  | none =>
    have rejected := List.find?_eq_none.mp found witness present
    simp [source] at rejected
  | some entry =>
    have selected := List.mem_of_find?_eq_some found
    have selectedId : (entry.1 == id) = true := List.find?_some (p := fun (e : Nat × Nat × Nat) => e.1 == id) found
    have source := beq_iff_eq.mp selectedId
    simp only [requests, List.mem_filter, List.mem_eraseDups, Bool.and_eq_true] at selected
    refine ⟨entry, selected.1, source, selected.2.1, ?_⟩
    change (match requests.find? (·.1 == id) with
      | some e => currentJoinDestination g (joinDestination e.2)
      | none => s.dfd id) = _
    rw [found]

/-- The destination recorded for a new attacker has a current defender. -/
theorem new_attacker_recorded_destination_has_defender (s : CC) (id : Nat)
    (fresh : id ∉ s.atk) (attacking : id ∈ (absorb s).atk) :
    hasJoinDefender s.c.ps.s.g s.c.ps.active s.prot ((absorb s).dfd id) = true := by
  obtain ⟨entry, _, _, eligible, recorded⟩ :=
    new_attacker_has_recorded_destination s id fresh attacking
  rw [recorded]
  simp only [joinOK, Bool.and_eq_true] at eligible
  exact eligible.2.1.2

/-- An explicit pending target determines the recorded destination if
the creature joins the attack. -/
theorem new_attacker_respects_explicit_destination (s : CC) (id : Nat)
    (fresh : id ∉ s.atk) (attacking : id ∈ (absorb s).atk)
    (specified : Nat × Nat × Nat) (pending : specified ∈ s.c.ps.s.g.joinAtk.drop s.joined)
    (source : specified.1 = id) (required : chosenJoinTarget specified.2.1 = false) :
    (absorb s).dfd id = currentJoinDestination s.c.ps.s.g (joinDestination specified.2) := by
  obtain ⟨entry, _, entrySource, eligible, recorded⟩ :=
    new_attacker_has_recorded_destination s id fresh attacking
  exact recorded.trans (specified_join_destination _ _ _ entry specified s.prot eligible
    pending (source.trans entrySource.symm) required)

/-- Incompatible explicit targets prevent a new attacker from joining. -/
theorem conflicting_explicit_destinations_prevent_join (s : CC) (id : Nat)
    (fresh : id ∉ s.atk) (first second : Nat × Nat × Nat)
    (firstPending : first ∈ s.c.ps.s.g.joinAtk.drop s.joined)
    (secondPending : second ∈ s.c.ps.s.g.joinAtk.drop s.joined)
    (firstSource : first.1 = id) (secondSource : second.1 = id)
    (firstRequired : chosenJoinTarget first.2.1 = false)
    (secondRequired : chosenJoinTarget second.2.1 = false)
    (different : currentJoinDestination s.c.ps.s.g (joinDestination first.2) ≠
      currentJoinDestination s.c.ps.s.g (joinDestination second.2)) :
    id ∉ (absorb s).atk := by
  intro attacking
  have firstRecorded :=
    new_attacker_respects_explicit_destination s id fresh attacking first firstPending firstSource firstRequired
  have secondRecorded :=
    new_attacker_respects_explicit_destination s id fresh attacking second secondPending secondSource secondRequired
  exact different (firstRecorded.symm.trans secondRecorded)

/-- the general form: an object that no new entry lets join stays out of the attackers -/
theorem not_join (s : CC) (i : Nat) (ha : i ∉ s.atk)
    (hn : ∀ e ∈ s.c.ps.s.g.joinAtk.drop s.joined, e.1 = i → joinOK s.c.ps.s.g s.c.ps.active e s.joined s.prot = false) :
    i ∉ (absorb s).atk := by
  intro attacking
  obtain ⟨entry, pending, source, eligible⟩ := new_attacker_has_eligible_request s i ha attacking
  rw [hn entry pending source] at eligible
  exact Bool.false_ne_true eligible

/-- 506.3b: controlled outside the attacking side: never attacking -/
theorem other_ctrl_never (s : CC) (i : Nat) (p : SB.Perm) (ha : i ∉ s.atk)
    (hp : permOf s.c.ps.s.g i = some p) (hc : seatAllowed s.c.ps.s.g s.c.ps.active p.ctrl = false) : i ∉ (absorb s).atk := by
  apply not_join s i ha
  intro e _ he
  have : (permOf s.c.ps.s.g e.1).any (fun p => seatAllowed s.c.ps.s.g s.c.ps.active p.ctrl && !p.hasType SB.CT.battle) = false := by
    rw [he, hp]; simp [hc]
  simp [joinOK, this]

/-- 506.3f: a battle put onto the battlefield attacking is never attacking -/
theorem battle_never (s : CC) (i : Nat) (p : SB.Perm) (ha : i ∉ s.atk)
    (hp : permOf s.c.ps.s.g i = some p) (hb : p.hasType SB.CT.battle = true) : i ∉ (absorb s).atk := by
  apply not_join s i ha
  intro e _ he
  have : (permOf s.c.ps.s.g e.1).any (fun p => seatAllowed s.c.ps.s.g s.c.ps.active p.ctrl && !p.hasType SB.CT.battle) = false := by
    rw [he, hp]; simp [hb]
  simp [joinOK, this]

/-- 506.3g: a resolving join effect cannot create a block by a battle,
even when the battle also has the creature type. -/
theorem battle_never_joins_block (s : CC) (id attacker : Nat) (p : SB.Perm)
    (battle : permOf s.c.ps.s.g id = some p) (typeBattle : p.hasType SB.CT.battle = true)
    (absent : (id, attacker) ∉ s.blk) : (id, attacker) ∉ (absorb s).blk := by
  intro joined
  have blocked : (id, attacker) ∈ s.blk ++
      (s.c.ps.s.g.joinBlk.drop s.joinedB).filter (joinBlkOK (absorbA s)) := joined
  rcases List.mem_append.mp blocked with already | added
  · exact absent already
  · have accepted := (List.mem_filter.mp added).2
    have same : permOf (absorbA s).c.ps.s.g id = some p := battle
    simp [joinBlkOK, same, typeBattle] at accepted

/-- 506.3c: every entry for i names an attack target that is gone or of the wrong kind: never attacking -/
theorem bad_target_never (s : CC) (i : Nat) (ha : i ∉ s.atk)
    (ht : ∀ e ∈ s.c.ps.s.g.joinAtk.drop s.joined, e.1 = i → joinTgtOK s.c.ps.s.g (joinDestination e.2) = false) :
    i ∉ (absorb s).atk := by
  apply not_join s i ha
  intro e he hi
  simp [joinOK, ht e he hi]

/-- 508.4a–b: a join request whose destination has no current defending
player cannot add an attacker to combat. -/
theorem no_defender_never_joins (s : CC) (id : Nat) (absent : id ∉ s.atk)
    (invalid : ∀ entry ∈ s.c.ps.s.g.joinAtk.drop s.joined, entry.1 = id →
      hasJoinDefender s.c.ps.s.g s.c.ps.active s.prot
        (currentJoinDestination s.c.ps.s.g (joinDestination entry.2)) = false) :
    id ∉ (absorb s).atk := by
  apply not_join s id absent
  intro entry present source
  simp [joinOK, invalid entry present source]

/-- 506.3c for players: a player who has left the game (lost) can't be attacked by a joining creature -/
theorem left_player_target (g : Game) (n : Nat) (q : SB.Pl) (hq : g.pls[n]? = some q) (hl : q.lost = true) :
    joinTgtOK g (.pl n) = false := by
  simp [joinTgtOK, hq, hl]

/-- 506.3c: a planeswalker target that is no planeswalker or battle on the battlefield now (R22:
either kind counts) -/
theorem gone_pw_target (g : Game) (n : Nat) (h : ∀ p, permOf g n = some p → p.pw = false ∧ p.hasType SB.CT.battle = false) :
    joinTgtOK g (.pw n) = false := by
  simp only [joinTgtOK]
  cases hp : permOf g n with
  | none => rfl
  | some p => simp [(h p hp).1, (h p hp).2]


/-- 506.3c (R22, GAPS 317): the target is read now: an entry recorded against a planeswalker whose
object is now a battle (or the reverse) still has a legal target -/
theorem kind_switch (g : Game) (n : Nat) (p : SB.Perm) (hp : permOf g n = some p) (hk : (p.pw || p.hasType SB.CT.battle) = true) :
    joinTgtOK g (.pw n) = true ∧ joinTgtOK g (.battle n) = true := by
  simp [joinTgtOK, hp, hk]
/-- 506.3a/508.4c: an object that is not a creature on the battlefield never joins -/
theorem noncreature_never (s : CC) (i : Nat) (ha : i ∉ s.atk) (hb : onBfId s.c.ps.s.g i = false) :
    i ∉ (absorb s).atk := by
  apply not_join s i ha
  intro e _ he
  simp [joinOK, he, hb]

end CR.JoinCombat

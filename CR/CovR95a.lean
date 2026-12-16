import CR.GameValidAllP6
import CR.EnterAttacking
import CR.LandNoCast
import CR.UnseatedEff
/-!
# R95a leaf sweep: behaviour theorems on the loop's own functions (no hub edit)

Every theorem is quantified over all states and is about a function the loop (`fcstep`) runs.
No definitional citations.

* 405.6c / 113.4  a mana ability resolves immediately: its mana is in the pool at once, nothing goes
                  on the stack, the priority holder is unchanged (`mana_immediate`); it can be
                  activated without priority while a cost is being paid (`mana_without_priority`)
* 405.6f / 117.2d state-based actions do not use the stack (`sba_no_stack`, `sbaL_no_stack`) and are
                  dealt with before a player would receive priority (`sba_before_priority`)
* 503.1a / 508.2b / 509.2a / 510.3a  whenever a player can hold priority after an input, every
                  ability that triggered has been put on the stack: none waits (`triggers_before_priority`),
                  in every step (so in upkeep, declare attackers, declare blockers, combat damage)
* 508.4a / 508.4b a creature put onto the battlefield attacking (or made attacking) a player no
                  longer in the game never becomes an attacking creature (`absent_player_never_attacked`)
* 602.5           a prohibited activation is not begun: the loop's state is unchanged (`prohibited_not_begun`)
* 703.4i / 703.4j / 703.4k  the declarations are turn-based actions of their own steps: attackers by
                  the active player in the declare attackers step only, blockers in the declare blockers
                  step only, damage assignment in the combat damage step only (`attack_tba`, `block_tba`,
                  `assign_tba`). "Immediately after the step begins" (before priority) is not claimed here.
-/
namespace CR.CovR95a
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (405.6c): an accepted mana ability resolves immediately: its mana is in the
controller's pool right away, nothing is put on the stack and the priority holder does not change -/
theorem mana_immediate (mab : GO → List MAb) (paying : Bool) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hh : c.ps.holder = pl) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (mab o)[k]? = some a) (free : detained c.ps.s.g src = false) (ht : a.tapC = false ∨ tapOK o = true) :
    (activateMana mab paying c pl src k).pools = c.pools.set pl ((c.pools.getD pl {}).add a.out) ∧
    (activateMana mab paying c pl src k).ps.s.stack = c.ps.s.stack ∧
    (activateMana mab paying c pl src k).ps.holder = c.ps.holder := by
  refine ⟨?_, mana_no_stack mab paying c pl src k⟩
  unfold activateMana
  rcases ht with h | h <;> simp [hh, hf, hc, ha, h, free]

/-- THEOREM (113.4): a mana ability can be activated by a player who does not have priority while
that player is paying a cost (`paying`): the mana is produced all the same, off the stack -/
theorem mana_without_priority (mab : GO → List MAb) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hh : seatAllowed c.ps.s.g c.ps.holder pl = false) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (mab o)[k]? = some a) (free : detained c.ps.s.g src = false) (ht : a.tapC = false ∨ tapOK o = true) :
    (activateMana mab true c pl src k).pools = c.pools.set pl ((c.pools.getD pl {}).add a.out) ∧
    (activateMana mab true c pl src k).ps.s.stack = c.ps.s.stack := by
  refine ⟨?_, (mana_no_stack mab true c pl src k).1⟩
  unfold activateMana
  rcases ht with h | h <;> simp [hf, hc, ha, h, free]

/-- THEOREM (405.6f): a round of state-based actions does not use the stack -/
theorem sba_no_stack (abil : GO → List GPat) (s : WG) : (wstep abil s).stack = s.stack := by
  unfold wstep; split <;> rfl

/-- THEOREM (405.6f): the same on the recomputed board (613 before 704.3), as the loop runs it -/
theorem sbaL_no_stack (abil : GO → List GPat) (s : WG) : (wstepL abil s).stack = s.stack := by
  unfold wstepL; split
  · exact sba_no_stack abil _
  · rfl

/-- THEOREM (117.2d): state-based actions are dealt with before a player would receive priority:
after any input of a game in which this held before, whenever a player can hold priority no
state-based action applies -/
theorem sba_before_priority (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : Settled s)
    (hp : (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.stepDone = false) :
    Gm.applies (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g = false :=
  (fcstep_settled R ctr cpy dest tgt legal X a s i h hp).1

/-- THEOREM (503.1a, 508.2b, 509.2a, 510.3a): the abilities that triggered during a step's
turn-based action, during a declaration or while state-based actions were performed are all put
onto the stack before any player gets priority: after any input, whenever a player can hold
priority, no triggered ability is still waiting. Holds in every step, so in particular in the
upkeep (503.1a), declare attackers (508.2b), declare blockers (509.2a) and combat damage (510.3a) steps -/
theorem triggers_before_priority (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : Settled s)
    (hp : (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.stepDone = false) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.pend = [] :=
  (fcstep_settled R ctr cpy dest tgt legal X a s i h hp).2

/-- THEOREM (508.4a, 508.4b): a creature that would be put onto the battlefield attacking a player
who is no longer in the game (or that an effect says is attacking such a player) never becomes an
attacking creature: combat does not take it in -/
theorem absent_player_never_attacked (s : CC) (i : Nat) (ha : i ∉ s.atk)
    (hx : ∀ e ∈ s.c.ps.s.g.joinAtk.drop s.joined, e.1 = i →
      ∃ n, e.2 = (0, n) ∧ (s.c.ps.s.g.pls[n]?).any (fun p => !p.lost) = false) :
    i ∉ (absorb s).atk := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact ha h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    simp only [List.mem_filter, List.mem_eraseDups, Bool.and_eq_true] at he
    obtain ⟨n, hn, hl⟩ := hx e he.1 rfl
    have : joinTgtOK s.c.ps.s.g (joinDestination e.2) = false := by
      simpa [joinDestination, chosenJoinTarget, hn, joinTgt, joinTgtOK] using hl
    simp [joinOK, this] at he

/-- THEOREM (602.5): a player can't begin to activate an ability that is prohibited from being
activated (its per-turn limit is used up, or a loyalty ability of that permanent was already
activated this turn): the input changes nothing -/
theorem prohibited_not_begun (R ctr cpy dest tgt legal X a) (s : FC) (mv : Move) (tg : Option (List Tgt))
    (hd : s.cc.c.ps.stepDone = false) (hb : actBlocked R s mv = true) :
    fcstep R ctr cpy dest tgt legal X a s (.m mv tg) = s := by
  simp [fcstep, hd, hb]

/-- THEOREM (703.4i): declaring attackers is the turn-based action of the declare attackers step,
made by the active player: there the input is the active player's declaration move, and in any
other step that gives priority it does nothing -/
theorem attack_tba (R ctr cpy dest tgt legal X a) (s : FC) (as : List (Nat × ATgt))
    (hd : s.cc.c.ps.stepDone = false) :
    (s.pos.step = .attackers → attackProposalOK R.table.n s as = true → fcstep R ctr cpy dest tgt legal X a s (.attack as) =
      { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active (.attackAt s.pos.active as) s.cc }) ∧
    (s.pos.step ≠ .attackers → fcstep R ctr cpy dest tgt legal X a s (.attack as) = s) := by
  constructor
  · intro h hok; simp [fcstep, hd, h, hok]
  · intro h; simp [fcstep, hd, h]

/-- 508.1: one illegal proposed target invalidates the declaration as a whole. -/
theorem attack_illegal_target_rollback (R ctr cpy dest tgt legal X a) (s : FC)
    (as : List (Nat × ATgt)) (x : Nat × ATgt) (hx : x ∈ as)
    (hd : s.cc.c.ps.stepDone = false)
    (ht : atkTgtOK s.cc.c.ps.s.g s.cc.prot R.table.n s.pos.active x.2 = false) :
    fcstep R ctr cpy dest tgt legal X a s (.attack as) = s := by
  have h : attackProposalOK R.table.n s as = false := by
    cases hOK : attackProposalOK R.table.n s as
    · rfl
    · simp only [attackProposalOK, Bool.and_eq_true, List.all_eq_true] at hOK
      have hxOK := hOK.2 x hx
      simp [ht] at hxOK
  simp [fcstep, hd, h]

/-- A declaration in single-defender combat cannot include a target
belonging to a different defending player. -/
theorem attack_different_defender_rollback (R ctr cpy dest tgt legal X a) (s : FC)
    (as : List (Nat × ATgt)) (x : Nat × ATgt) (included : x ∈ as)
    (ready : s.cc.c.ps.stepDone = false)
    (different : reselectionMatchesChosenDefender s.cc x.2 = false) :
    fcstep R ctr cpy dest tgt legal X a s (.attack as) = s := by
  have rejected : attackProposalOK R.table.n s as = false := by
    cases accepted : attackProposalOK R.table.n s as with
    | false => rfl
    | true =>
      simp only [attackProposalOK, Bool.and_eq_true, List.all_eq_true] at accepted
      have entry := accepted.2 x included
      simp [different] at entry
  simp [fcstep, ready, rejected]

theorem accepted_attack_in_range (s : FC) (n : Nat) (attacks : List (Nat × ATgt))
    (entry : Nat × ATgt) (included : entry ∈ attacks)
    (accepted : attackProposalOK n s attacks = true) :
    combatTargetInRange s.cc entry = true := by
  simp only [attackProposalOK, Bool.and_eq_true, List.all_eq_true] at accepted
  exact (accepted.2 entry included).2.2.2

/-- Every target in an accepted single-defender declaration belongs to
the chosen defending player. -/
theorem accepted_attack_uses_chosen_defender (s : FC) (n defender : Nat)
    (as : List (Nat × ATgt)) (x : Nat × ATgt) (included : x ∈ as)
    (chosen : s.cc.chosenCombatDefender = some defender)
    (accepted : attackProposalOK n s as = true) :
    defOf s.cc.c.ps.s.g s.cc.prot x.2 = some defender := by
  simp only [attackProposalOK, Bool.and_eq_true, List.all_eq_true] at accepted
  have entry := accepted.2 x included
  simpa [reselectionMatchesChosenDefender, chosen] using entry.2.2.1

/-- 508.1: a second declaration in this combat leaves the state unchanged. -/
theorem attack_repeat_rollback (R ctr cpy dest tgt legal X a) (s : FC)
    (as : List (Nat × ATgt)) (hd : s.cc.c.ps.stepDone = false)
    (h : s.cc.attacksDeclared = true) :
    fcstep R ctr cpy dest tgt legal X a s (.attack as) = s := by
  simp [fcstep, hd, attackProposalOK, h]

/-- THEOREM (703.4j): declaring blockers is the turn-based action of the declare blockers step,
made by the defending player; in any other step the input does nothing -/
theorem block_tba (R ctr cpy dest tgt legal X a) (s : FC) (B : List (Nat × Nat))
    (hd : s.cc.c.ps.stepDone = false) :
    (s.pos.step = .blockers → blockProposalOK s.cc B = true → fcstep R ctr cpy dest tgt legal X a s (.block B) =
      { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
                       (.block ((s.pos.active + 1) % R.table.n) B) s.cc }) ∧
    (s.pos.step ≠ .blockers → fcstep R ctr cpy dest tgt legal X a s (.block B) = s) := by
  constructor
  · intro h hfirst; simp [fcstep, hd, h, hfirst]
  · intro h; simp [fcstep, hd, h]

/-- 509.1: once the combined blocker declaration has taken effect, another
declaration cannot overwrite it. -/
theorem block_repeat_rollback (R ctr cpy dest tgt legal X a) (s : FC)
    (B : List (Nat × Nat)) (hd : s.cc.c.ps.stepDone = false)
    (h : s.cc.blocksDeclared = true) :
    fcstep R ctr cpy dest tgt legal X a s (.block B) = s := by
  simp [fcstep, hd, blockProposalOK, h]

/-- 509.1: if a proposed pair violates a modeled restriction, the loop
rejects the entire declaration. -/
theorem block_illegal_pair_rollback (R ctr cpy dest tgt legal X a) (s : FC)
    (B : List (Nat × Nat)) (pair : Nat × Nat) (hin : pair ∈ B)
    (hout : pair ∉ blkDecl s.cc B) (hd : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.block B) = s := by
  have hne : blkDecl s.cc B ≠ B := fun he => hout (he.symm ▸ hin)
  simp [fcstep, hd, blockProposalOK, hne]

/-- 703.4k and 805.10f: the damage input runs in the damage step
when its order and assignment are legal. -/
theorem assign_tba (R ctr cpy dest tgt legal X a) (s : FC) (asg : List (Nat × Tgt × Nat))
    (hd : s.cc.c.ps.stepDone = false) :
    (s.pos.step = .damage → damageAnnouncementsOK s.cc asg = true →
      damageProposalOK s.cc asg = true →
      fcstep R ctr cpy dest tgt legal X a s (.fight asg) =
        { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
                         (.fight ((s.pos.active + 1) % R.table.n) asg) s.cc }) ∧
    (s.pos.step ≠ .damage ∨ damageAnnouncementsOK s.cc asg = false ∨ damageProposalOK s.cc asg = false →
      fcstep R ctr cpy dest tgt legal X a s (.fight asg) = s) := by
  constructor
  · intro hstep horder hlegal
    simp [fcstep, hd, hstep, horder, hlegal]
  · rintro (hstep | horder | hlegal) <;> simp [fcstep, hd, *]

theorem illegal_damage_rolls_back (R ctr cpy dest tgt legal X a) (s : FC)
    (assignments : List (Nat × Tgt × Nat)) (ready : s.cc.c.ps.stepDone = false)
    (illegal : damageProposalOK s.cc assignments = false) :
    fcstep R ctr cpy dest tgt legal X a s (.fight assignments) = s :=
  (assign_tba R ctr cpy dest tgt legal X a s assignments ready).2 (.inr (.inr illegal))

/-- THEOREM (300.2a): an object that is both a land and another card type can only be played as a
land, never cast as a spell: whatever its other types, announcing a card whose name is a land
card as a spell changes nothing (the land play of 305.1 is its only way onto the battlefield from hand) -/
theorem land_with_other_type_not_cast (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hl : R.isLand o.p.name = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s :=
  LandNoCast.castC_land_refused R ctr cpy dest tgt legal X a s i md x tg o hd hf hl

/-- THEOREM (702.37d): a card can't normally be cast face down; only a morph-type ability allows
it: announcing a face-down cast of a card that has no face-down profile changes nothing -/
theorem facedown_needs_morph (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hp : R.fdProf o.p.name = none) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv true) = s := by
  have hp' : (ckR R o).fdProf o.p.name = none := hp
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, fdChoiceOK, hp',
    Option.isSome_none, Bool.not_true, Bool.false_or, Bool.false_and, Bool.and_false]

/-- THEOREM (702.10c): a creature with haste can pay a {T} cost even though it came under its
controller's control this turn: its tap-cost mana ability is accepted and produces its mana -/
theorem haste_taps_for_mana (mab : GO → List MAb) (paying : Bool) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hh : c.ps.holder = pl) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (mab o)[k]? = some a) (hu : o.p.tapped = false) (hs : o.p.has SB.Flag.sick = true)
    (hha : o.p.has SB.Flag.haste = true) (free : detained c.ps.s.g src = false) :
    (activateMana mab paying c pl src k).pools = c.pools.set pl ((c.pools.getD pl {}).add a.out) :=
  (mana_immediate mab paying c pl src k o a hh hf hc ha free (.inr (by unfold tapOK; rw [hu, hha]; simp))).1

/-- THEOREM (800.4e): combat damage that would go to a player who has left the game is not dealt:
on the loop's damage path nothing changes (no life loss, no poison, no lifelink gain, no event) -/
theorem combat_damage_departed (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat) (h : liveP g pl = false) :
    primD sp src g (.dmgPl pl n true) = g :=
  UnseatedEff.primD_dead sp src g pl n true h

/-- THEOREM (800.4k): a turn that a player who has left the game would begin does not begin: when
the loop's turn advance starts a new turn (extra turns included) while anyone is still in the
game, the new active player is a player still in the game -/
theorem departed_player_no_turn (n : Nat) (g : Game) (a : Bool) (p : TurnPos) (hu : (advanceG n g a p).step = .untap)
    (h : ∃ k, k < n ∧ (g.pls[(p.active + 1 + k) % n]?).any (fun x => !x.lost) = true) :
    (g.pls[(advanceG n g a p).active]?).any (fun x => !x.lost) = true :=
  advanceG_in n g a p hu h

/-- THEOREM (802.4a): a defending player blocks only with creatures they control, and those
creatures block only attackers attacking that player, a planeswalker that player controls or a
battle that player protects: every block the loop records was made by an untapped creature of
the player defending against that very attacker -/
theorem block_only_own_attackers (R ctr cpy dest tgt legal X dp B) (s : CC) (b : Nat × Nat)
    (hb : b ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk) :
    ∃ d, blkDef s b.2 = some d ∧ b.1 ∈ blockersOf s.c.ps.s.g d :=
  block_by_defender R ctr cpy dest tgt legal X dp B s b hb

theorem addBand_same (g : Game) (atk : List Nat) (dfd : Nat → ATgt) (acc : List (List Nat)) (b x : List Nat)
    (hx : x ∈ addBand g atk dfd acc b) :
    x ∈ acc ∨ (x = b ∧ b.all (fun a => dfd a == dfd (b.headD 0)) = true) := by
  unfold addBand at hx; split at hx
  · rename_i h
    rcases List.mem_append.mp hx with h1 | h1
    · exact .inl h1
    · simp only [Bool.and_eq_true] at h
      exact .inr ⟨by simpa using h1, h.2⟩
  · exact .inl hx

theorem bands_one_target (g : Game) (atk : List Nat) (dfd : Nat → ATgt) :
    ∀ (bs acc : List (List Nat)), (∀ x ∈ acc, x.all (fun a => dfd a == dfd (x.headD 0)) = true) →
      ∀ x ∈ bs.foldl (addBand g atk dfd) acc, x.all (fun a => dfd a == dfd (x.headD 0)) = true
  | [], _, h, x, hx => h x hx
  | b :: bs, acc, h, x, hx =>
    bands_one_target g atk dfd bs (addBand g atk dfd acc b)
      (fun y hy => by
        rcases addBand_same g atk dfd acc b y hy with h1 | h1
        · exact h y h1
        · rw [h1.1]; exact h1.2) x hx

/-- THEOREM (802.3b): creatures in a band can't attack different players: in every band the loop
accepts, each member attacks the same player, planeswalker or battle as the band's first member -/
theorem band_attacks_one_player (R ctr cpy dest tgt legal X ap bs) (s : CC) (x : List Nat)
    (hx : x ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s).bands) :
    x.all (fun a => s.dfd a == s.dfd (x.headD 0)) = true :=
  bands_one_target s.c.ps.s.g s.atk s.dfd bs [] (fun _ h => by cases h) x (by simpa [CMove.apply0] using hx)

end CR.CovR95a

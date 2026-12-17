import CR.GameValidStack
import CR.GameLand
import CR.DayNightPrev
import CR.Divide
import CR.Dig
import CR.GameValidAllP1
import CR.GameValidAllP2
import CR.GameValidAllP3
import CR.GameValidAllP4
-- part 5 of CR.GameValidAll (lines 1111-1358 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM: whole games in the rules' turn order — real casting/activation, priority,
resolution, and combat declared at its own steps (attackers 508, blockers 509, damage 510
with first/double strike) — never reach an invalid state. -/
theorem fcrun_ok (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCOK (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => fcrun_ok R ctr cpy dest tgt legal X a is _ (fcstep_ok R ctr cpy dest tgt legal X a s i h)

theorem advance_active_lt (n : Nat) (hn : 0 < n) (a : Bool) (p : TurnPos) (h : p.active < n) :
    (advance n a p).active < n := by
  unfold advance; split
  · split <;> exact h
  · split <;> exact h
  · split
    · exact h
    · exact Nat.mod_lt _ hn

theorem nextSeat_lt (n : Nat) (hn : 0 < n) (g : Game) (cur : Nat) : nextSeat n g cur < n := by
  exact Nat.mod_lt _ hn

theorem advanceG_active_lt (n : Nat) (hn : 0 < n) (g : Game) (a : Bool) (p : TurnPos) (h : p.active < n) :
    (advanceG n g a p).active < n := by
  by_cases ho : sharedPoison g = true ∧ p.turn = 1 ∧ p.step = .upkeep
  · simpa [advanceG, ho] using h
  simp only [advanceG, ho, ite_false]
  split
  · change ((xtNext n g).bind (extraTurnSeat n g)).getD (nextSeat n g p.active) < n
    cases hx : xtNext n g with
    | none => exact nextSeat_lt n hn g p.active
    | some pl =>
      have available := List.find?_some hx
      cases chosen : extraTurnSeat n g pl with
      | none => simp [xtOK, chosen] at available
      | some seat => simpa [chosen] using (extraTurnSeat_live n g pl seat chosen).1
  · exact advance_active_lt n hn a p h

/-- THEOREM (800.4a): a new turn never goes to a player who has left while anyone is still in
(R31: an extra turn goes only to a player still in the game, 500.7) -/
theorem advanceG_in (n : Nat) (g : Game) (a : Bool) (p : TurnPos) (hu : (advanceG n g a p).step = .untap)
    (h : ∃ k, k < n ∧ (g.pls[(p.active + 1 + k) % n]?).any (fun x => !x.lost) = true) :
    (g.pls[(advanceG n g a p).active]?).any (fun x => !x.lost) = true := by
  have ho : ¬ (sharedPoison g = true ∧ p.turn = 1 ∧ p.step = .upkeep) := by
    intro ho
    simp [advanceG, ho] at hu
  have hs : (advance n a p).step = .untap := by
    simp only [advanceG, ho, ite_false] at hu
    split at hu <;> simpa using hu
  simp only [advanceG, ho, ite_false, hs, ite_true]
  cases hx : xtNext n g with
  | some pl =>
    have available := List.find?_some hx
    cases chosen : extraTurnSeat n g pl with
    | none => simp [xtOK, chosen] at available
    | some seat => simpa [chosen] using (extraTurnSeat_live n g pl seat chosen).2.1
  | none =>
  change (g.pls[nextSeat n g p.active]?).any (fun x => !x.lost) = true
  have fallback : (g.pls[(p.active + 1 +
      (nextSeatOffset n g p.active (fun _ => true)).getD 0) % n]?).any
        (fun x => !x.lost) = true := by
    unfold nextSeatOffset
    simp only [Bool.and_true]
    cases hf : (List.range n).find? (fun k =>
        (g.pls[(p.active + 1 + k) % n]?).any (fun x => !x.lost)) with
    | some k => simpa [hf] using List.find?_some hf
    | none =>
      obtain ⟨k, hk, hi⟩ := h
      have := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
      simp_all
  unfold nextSeat
  split
  · cases ho : nextSeatOffset n g p.active (fun seat => teamOf g seat != teamOf g p.active) with
    | some k =>
      have hk := List.find?_some ho
      simp only [Bool.and_eq_true] at hk
      simpa [ho] using hk.1
    | none => simpa [ho] using fallback
  · exact fallback

def FCPrio (n : Nat) (s : FC) : Prop := PrioOK n s.cc.c ∧ s.pos.active < n

/-- Priority is unchanged by target announcements and event collection. Keep their
state arguments explicit so elaboration need not infer them through game projections. -/
theorem fcRound_prio (R ctr cpy dest tgt legal X ap) (pre cc : CC)
    (h : PrioOK R.table.n cc.c) :
    PrioOK R.table.n (fcRound R ctr cpy dest tgt legal X ap pre cc).c :=
  cmove_prio R ctr cpy dest tgt legal X (.t (.check R.table.n ap))
    (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc) h

theorem fcAgain_prio (R ctr cpy dest tgt legal X ap) (cc : CC) (h : PrioOK R.table.n cc.c) :
    PrioOK R.table.n (fcAgain R ctr cpy dest tgt legal X ap cc).c :=
  fcRound_prio R ctr cpy dest tgt legal X ap cc (annW tgt legal (tchPrune R.trinst cc)) h

theorem fcAfterMove_prio (R ctr cpy dest tgt legal X ap m) (before after : CC)
    (h : PrioOK R.table.n after.c) :
    PrioOK R.table.n (fcAfterMove R ctr cpy dest tgt legal X ap m before after).c := by
  have hw : ∀ (c : CC) es, PrioOK R.table.n c.c → PrioOK R.table.n (withEvs c es).c := fun _ _ h => h
  have ha : ∀ c : CC, PrioOK R.table.n c.c → PrioOK R.table.n (annW tgt legal (tchPrune R.trinst c)).c := fun _ h => h
  unfold fcAfterMove
  exact fcAgain_prio R ctr cpy dest tgt legal X ap _
    (fcRound_prio R ctr cpy dest tgt legal X ap before _ (ha _ (hw _ _ h)))

private theorem capply_prio (R ctr cpy dest tgt legal X m) (cc : CC)
    (h : PrioOK R.table.n cc.c) : PrioOK R.table.n (capply R ctr cpy dest tgt legal X m cc).c := by
  unfold capply; split
  · exact cmove_prio R ctr cpy dest tgt legal X m (costIn cc) h
  · exact cmove_prio R ctr cpy dest tgt legal X m cc h

theorem fcAct_prio (R ctr cpy dest tgt legal X ap m) (cc : CC) (h : PrioOK R.table.n cc.c) :
    PrioOK R.table.n (fcAct R ctr cpy dest tgt legal X ap m cc).c :=
  fcAfterMove_prio R ctr cpy dest tgt legal X ap m cc _ (capply_prio R ctr cpy dest tgt legal X m cc h)

/-- A relation preserved by a completed move remains true after its
events and triggers have been processed. -/
theorem fcAfterMove_rel (Rel : WG → WG → Prop) (trans : ∀ {a b c : WG}, Rel b c → Rel a b → Rel a c)
    (R ctr cpy dest tgt legal X ap m) (before after : CC)
    (done : Rel before.c.ps.s after.c.ps.s)
    (hm : ∀ (m : CMove) (cc : CC), Rel cc.c.ps.s (m.apply R ctr cpy dest tgt legal X cc).c.ps.s)
    (ht : ∀ (pre : Game) (cc : CC), Rel cc.c.ps.s (trigC R.abil R.tmore R.tonce pre cc).c.ps.s)
    (hw : ∀ (cc : CC) es, Rel cc.c.ps.s (withEvs cc es).c.ps.s)
    (ha : ∀ cc : CC, Rel cc.c.ps.s (annW tgt legal (tchPrune R.trinst cc)).c.ps.s) :
    Rel before.c.ps.s (fcAfterMove R ctr cpy dest tgt legal X ap m before after).c.ps.s := by
  have hr : ∀ pre cc : CC, Rel cc.c.ps.s (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s :=
    fun pre cc => trans (hm _ _) (ht pre.c.ps.s.g cc)
  have hg : ∀ c : CC, Rel c.c.ps.s (fcAgain R ctr cpy dest tgt legal X ap c).c.ps.s :=
    fun c => trans (hr c _) (ha c)
  unfold fcAfterMove
  exact trans (hg _) (trans (hr _ _) (trans (ha _) (trans (hw _ _) done)))

/-- Any transitive relation on window states that every move, trigger collection, event
append and target announcement keeps is kept by a whole accepted input. Shared by the
`fcstep_*` preservation theorems: stating the intermediate states here keeps elaboration
from unifying long `.after` chains through `fcAct`'s definition. -/
theorem fcAct_rel (Rel : WG → WG → Prop) (trans : ∀ {a b c : WG}, Rel b c → Rel a b → Rel a c)
    (R ctr cpy dest tgt legal X ap m) (cc : CC)
    (hm : ∀ (m : CMove) (cc : CC), Rel cc.c.ps.s (m.apply R ctr cpy dest tgt legal X cc).c.ps.s)
    (ht : ∀ (pre : Game) (cc : CC), Rel cc.c.ps.s (trigC R.abil R.tmore R.tonce pre cc).c.ps.s)
    (hw : ∀ (cc : CC) es, Rel cc.c.ps.s (withEvs cc es).c.ps.s)
    (ha : ∀ cc : CC, Rel cc.c.ps.s (annW tgt legal (tchPrune R.trinst cc)).c.ps.s)
    (h93 : ∀ (w : WG) (e : Nat → List (List Int)), (∀ k, k ≠ 93 → k ≠ ReplGame.rTag → e k = w.g.ext k) → Rel w { w with g := { w.g with ext := e } }) :
    Rel cc.c.ps.s (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s := by
  have hc : ∀ c : CC, Rel c.c.ps.s (capply R ctr cpy dest tgt legal X m c).c.ps.s := fun c => by
    unfold capply; split
    · exact
        trans (h93 _ _ (fun k hk row => by simp [hk, row])) (trans (hm m (costIn c)) (h93 _ _ (fun k hk row => by simp [hk, row])))
    · exact hm m c
  exact fcAfterMove_rel Rel trans R ctr cpy dest tgt legal X ap m cc _ (hc cc) hm ht hw ha

theorem fcCastAct_prio (R ctr cpy dest tgt legal X ap pl card required choice cc result)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result)
    (h : PrioOK R.table.n cc.c) : PrioOK R.table.n result.c := by
  rcases fcCastAct_cases R ctr cpy dest tgt legal X ap pl card required choice cc result success with
    rfl | ⟨_, _, rfl⟩
  · exact fcAct_prio R ctr cpy dest tgt legal X ap _ cc h
  · let move := CMove.t (.base (.cast pl card))
    have moved := capply_prio R ctr cpy dest tgt legal X move cc h
    exact fcAfterMove_prio R ctr cpy dest tgt legal X ap move cc _ moved

private theorem fcCastAct_prio_of_result (R ctr cpy dest tgt legal X ap pl card required choice cc)
    (s : FC) (n : Nat)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some s.cc)
    (seats : R.table.n = n) (h : PrioOK n cc.c) (active : s.pos.active < n) : FCPrio n s := by
  subst n
  exact ⟨fcCastAct_prio R ctr cpy dest tgt legal X ap pl card required choice cc s.cc success h, active⟩

theorem fcCastAct_rel (Rel : WG → WG → Prop) (trans : ∀ {a b c : WG}, Rel b c → Rel a b → Rel a c)
    (R ctr cpy dest tgt legal X ap pl card required choice cc result)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result)
    (hm : ∀ (m : CMove) (cc : CC), Rel cc.c.ps.s (m.apply R ctr cpy dest tgt legal X cc).c.ps.s)
    (ht : ∀ (pre : Game) (cc : CC), Rel cc.c.ps.s (trigC R.abil R.tmore R.tonce pre cc).c.ps.s)
    (hw : ∀ (cc : CC) es, Rel cc.c.ps.s (withEvs cc es).c.ps.s)
    (ha : ∀ cc : CC, Rel cc.c.ps.s (annW tgt legal (tchPrune R.trinst cc)).c.ps.s)
    (h93 : ∀ (w : WG) (e : Nat → List (List Int)), (∀ k, k ≠ 93 → k ≠ ReplGame.rTag → e k = w.g.ext k) →
      Rel w { w with g := { w.g with ext := e } })
    (hp : ∀ (w : WG) effect, PayE pl effect → Rel w { w with g := tokGone (effect.run w.g) }) :
    Rel cc.c.ps.s result.c.ps.s := by
  rcases fcCastAct_cases R ctr cpy dest tgt legal X ap pl card required choice cc result success with
    rfl | ⟨effect, valid, rfl⟩
  · exact fcAct_rel Rel trans R ctr cpy dest tgt legal X ap _ cc hm ht hw ha h93
  · let move := CMove.t (.base (.cast pl card))
    let cast := capply R ctr cpy dest tgt legal X move cc
    have moved : Rel cc.c.ps.s cast.c.ps.s :=
      trans (h93 _ _ (fun k hk row => by simp [hk, row]))
        (trans (hm move (costIn cc)) (h93 _ _ (fun k hk row => by simp [hk, row])))
    exact fcAfterMove_rel Rel trans R ctr cpy dest tgt legal X ap move cc _
      (trans (hp cast.c.ps.s effect valid) moved) hm ht hw ha

/-- fcAct_prio for a result state given by its cc (R27: the castC branch, whose input is marked face down) -/
theorem fcAct_prio2 (R' : Rules) (ctr cpy dest tg' legal X ap m) (cc : CC) (s2 : FC) (n : Nat)
    (he : s2.cc = fcAct R' ctr cpy dest tg' legal X ap m cc) (hT : R'.table.n = n) (hc : PrioOK n cc.c)
    (hp : s2.pos.active < n) : FCPrio n s2 := by
  subst hT; unfold FCPrio; rw [he]; exact ⟨fcAct_prio R' ctr cpy dest tg' legal X ap m cc hc, hp⟩

/-- the face-down mark (R27) touches no seat counter -/
theorem fdIn_prio (R : Rules) (fd ok : Bool) (nm : Nat) (c : CS) (n : Nat) (alt : Option Nat) (sp : Nat) (ad : List Nat) (gx : Option (Nat × Nat × Bool)) (asp : Option (Nat × Nat)) (ph : Nat × Nat) (h : PrioOK n c) : PrioOK n (fdIn R fd ok nm c alt sp ad gx asp ph) := by
  unfold fdIn; split
  · exact h
  · exact h

private theorem upReady_prio (R : Rules) (cc : CC) (pl i : Nat) (h : PrioOK R.table.n cc.c) :
    PrioOK R.table.n (upReady R cc pl i).c := by
  exact h

set_option maxHeartbeats 1000000 in
theorem fcstep_prio (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCPrio R.table.n s) :
    FCPrio R.table.n (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hn := R.table.hn
  have hcm : ∀ (R' : Rules) tg' (m : CMove), R'.table.n = R.table.n →
      FCPrio R.table.n { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } := by
    intro R' tg' m hT
    have h1 : PrioOK R'.table.n s.cc.c := by rw [hT]; exact h.1
    have := fcAct_prio R' ctr cpy dest tg' legal X s.pos.active m s.cc h1
    rw [hT] at this; exact ⟨this, h.2⟩
  have hcmA : ∀ (mv : Move) tg (R' : Rules) tg' (m : CMove), R'.table.n = R.table.n →
      FCPrio R.table.n { preAct s tg mv with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m (preAct s tg mv).cc } := by
    intro mv tg R' tg' m hT
    have hs : (preAct s tg mv).cc.c.ps = { s.cc.c.ps with s := (preAct s tg mv).cc.c.ps.s } ∧ (preAct s tg mv).pos = s.pos := by
      unfold preAct; split <;> exact ⟨rfl, rfl⟩
    have h1 : PrioOK R'.table.n (preAct s tg mv).cc.c := by
      rw [hT]; unfold preAct; split
      · exact h.1
      · exact h.1
    have := fcAct_prio R' ctr cpy dest tg' legal X s.pos.active m (preAct s tg mv).cc h1
    rw [hT] at this; exact ⟨this, hs.2 ▸ h.2⟩
  unfold fcstep; dsimp only
  by_cases hd : s.cc.c.ps.stepDone = true
  · rw [if_pos hd]
    split
    · refine ⟨discStep_prio R ctr cpy dest tgt legal X s i h.1, ?_⟩
      unfold discStep; split
      · dsimp only; split <;> exact h.2
      · exact h.2
    · have hp : (pnext R a (fsOf s)).active < R.table.n := by
        exact pnext_active_lt R a (fsOf s) h.2 (advanceG_active_lt _ hn _ _ _ h.2)
      have h1 : PrioOK R.table.n { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c } := by
        unfold advStepX; dsimp only
        by_cases hk : skipsAt R a (fsOf s) = true
        · simp only [hk, ite_true]; exact ⟨hp, hp, hn⟩
        · simp only [hk]; exact ⟨hp, hp, hn⟩
      refine ⟨settleC_prio R _ h1, ?_⟩
      unfold advStepX; dsimp only
      by_cases hk : skipsAt R a (fsOf s) = true
      · simp only [hk, ite_true]; exact hp
      · simp only [hk]; exact hp
  · rw [if_neg hd]
    split
    · split
      · exact h
      · exact hcmA _ _ _ _ _ rfl
    · split; exact hcm _ _ _ rfl; exact h
    · split; exact hcm _ _ _ rfl; exact h
    · split; exact hcm _ _ _ rfl; exact h
    · rename_i j
      split
      · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ (landC_prio R s.cc.c (landActor R s j) j h.1), h.2⟩
      · exact h
    · split; exact hcm _ _ _ rfl; exact h
    · exact h
    · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ h.1, h.2⟩
    · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ h.1, h.2⟩
    · split
      · exact h
      · split
        · rename_i o _ _
          split
          · split
            · exact h
            · rename_i _ success
              refine fcCastAct_prio_of_result _ ctr cpy dest _ legal X _ _ _ _ _ _ _ _ success rfl ?_ h.2
              exact fdIn_prio _ _ _ o.p.name s.cc.c _ _ _ _ _ _ _ h.1
          · exact h
        · exact h
    · exact hcm _ _ _ rfl
    · split
      · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ (upReady_prio R s.cc _ _ h.1), h.2⟩
      · exact h
    · split
      · split
        · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ h.1, h.2⟩
        · exact h
      · exact h
    · split
      · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ h.1, h.2⟩
      · exact h

/-- MAIN THEOREM (turn-order form): every state of a whole game run in the rules' turn order
satisfies all invariants, including priority/active seats in range. -/
theorem fcrun_all (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCPrio R.table.n s →
      FCOK (fcrun R ctr cpy dest tgt legal X a is s) ∧ FCPrio R.table.n (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h, hp => ⟨h, hp⟩
  | i :: is, s, h, hp => fcrun_all R ctr cpy dest tgt legal X a is _
      (fcstep_ok R ctr cpy dest tgt legal X a s i h) (fcstep_prio R ctr cpy dest tgt legal X a s i hp)


/-- THEOREM (500.4): when a step or phase ends, every mana pool is empty as the next one begins
(before anything happens in it) -/
theorem pools_empty_on_step (ps : List Mana) : ∀ m ∈ emptyPools ps, m = {} := by
  intro m hm; simp only [emptyPools, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; rfl

theorem emptyPools_length (ps : List Mana) : (emptyPools ps).length = ps.length := by
  simp [emptyPools]

/-- THEOREM (104.3a): a player who concedes has lost the game -/
theorem concede_loses (g : Game) (pl : Nat) (h : pl < g.pls.length) :
    ((concedeG g pl).pls[pl]?).any (fun x => x.lost) = true := by
  simp [concedeG, h]

/-- 104.3a: conceding changes no other player and no object -/
theorem concede_others (g : Game) (pl k : Nat) (hk : k ≠ pl) :
    (concedeG g pl).pls[k]? = g.pls[k]? ∧ (concedeG g pl).objs = g.objs := by
  refine ⟨?_, rfl⟩
  simp only [concedeG, List.getElem?_mapIdx]
  cases g.pls[k]? <;> simp [hk]
/-- THEOREM (514.1): while the active player has more cards in hand than their maximum hand
size, no input ends the cleanup step: the turn position stays where it is -/
theorem cleanup_holds (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = true) :
    (fcstep R ctr cpy dest tgt legal X a s i).pos = s.pos := by
  unfold fcstep; simp only [hd, hh, ite_true]
  unfold discStep; split
  · dsimp only; split <;> rfl
  · rfl


/-- 603.3b, 805.7: ordering input sets the rank of an eligible source's ability. -/
theorem order_sets (g : Game) (pl : Nat) (rk) (k : Nat × Nat) (r : Nat) (h : rk.lookup k = some r)
    (hc : g.objs.any (fun o => o.p.id == k.1 && seatAllowed g pl o.p.ctrl) = true) :
    (setOrd g pl rk).tord k = r := by
  simp only [setOrd, h, hc, ite_true]

/-- 603.3b, 805.7: ordering input cannot alter the rank of an ineligible source's ability. -/
theorem order_not_others (g : Game) (pl : Nat) (rk) (k : Nat × Nat)
    (hc : g.objs.any (fun o => o.p.id == k.1 && seatAllowed g pl o.p.ctrl) = false) :
    (setOrd g pl rk).tord k = g.tord k := by
  simp only [setOrd]; split <;> simp only [hc, Bool.false_eq_true, ite_false]

/-- 704.5d/e: a settled board satisfies the lifetime checks for tokens and copies. -/
theorem settled_no_ceased (g : Game) (h : Gm.applies g = false) : ∀ o ∈ g.objs, ceasesOn (bfView g) o = false := by
  intro o ho
  simp only [Gm.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.1.2 o ho


/-- THEOREM (601.2b/c, 601.5): an illegal announcement (no such mode, X without {X}, wrong
number of targets, an illegal target) changes nothing -/
theorem castC_illegal (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : choiceOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, chR_up, hc, Bool.and_false, Bool.false_and]

/-- 601.2b: choosing an alternative or additional cost the card doesn't offer (or one twice)
makes the cast illegal: nothing happens -/
theorem castC_bad_cost (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : costChoiceOK (ckR R o) o.p.name alt adds = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, hc, Bool.and_false, Bool.false_and]

/-- 601.2d: an illegal division (a target given 0, parts not adding up) makes the cast illegal -/
theorem castC_bad_div (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : divChoiceOK (ckR R o) o.p.name md tg dv = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, hc, Bool.and_false, Bool.false_and]

/-- An announcement that fails the fused halves' target check leaves the state intact. -/
theorem castC_bad_fused_targets (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat)
    (tg : List Tgt) alt adds dv fd (o : GO)
    (ready : s.cc.c.ps.stepDone = false)
    (found : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (bad : fusedTargetsOK (ckR R o) s.cc.c.ps.s.g o fd
      (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) md tg = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  simp only [fcstep, ready, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o found,
    found, bad, Bool.and_false, Bool.false_and]

/-- 118.9: with an alternative cost chosen, it replaces the mana cost -/
theorem costA_alt (R : Rules) (nm j : Nat) (c : Cost) (h : (R.alts nm)[j]? = some c) :
    costA R nm (some j) [] nm = c := by
  simp [costA, List.getD, h]

/-- 601.2f: with no alternative and no additional costs the cost is the mana cost -/
theorem costA_plain (R : Rules) (nm : Nat) : costA R nm none [] = R.cost := by
  funext n; unfold costA; split <;> simp_all

/-- 118.8: each chosen additional cost adds its generic part -/
theorem costA_add_generic (R : Rules) (nm j : Nat) (c : Cost) (h : (R.adds nm)[j]? = some c) :
    (costA R nm none [j] nm).generic = (R.cost nm).generic + c.generic := by
  simp [costA, h, costPlus]

/-- 107.3 + 601.2f: with X = x the spell costs x more generic per {X} -/
theorem costX_generic (R : Rules) (nm x : Nat) :
    (costX R nm x nm).generic = (R.cost nm).generic + x * R.xs nm := by
  simp [costX]

end CR.GameValidAll

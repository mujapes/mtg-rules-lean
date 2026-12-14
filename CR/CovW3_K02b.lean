import CR.CovW3_K05
/-!
# W3 K02/K05: declaration triggers on the loop (508.1m, 508.2, 508.2b, 509.1i, 509.2a, 603.3)

The attack and block declaration moves log their declaration events (CMove.apply: logC of declEvs,
509.3/508.3); the input's first trigger round (fcAct = fcAgain (fcRound .. cc (annW (tchPrune (withEvs
(m.apply cc) ..))))) reads the log beyond the state before the move, so every declaration event is
seen by the trigger step, and what it triggers is on the stack when the round ends (CovW3_K05), before
the active player gets priority.
-/
namespace CR.CovW3_K02b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CovW3_K05

theorem revealAll_pre (g : Game) : ∃ l, (RevealLoop.revealAll g).evs = g.evs ++ l := by
  unfold RevealLoop.revealAll
  generalize RevealLoop.leftDown g = ids
  induction ids generalizing g with
  | nil => exact ⟨[], by simp⟩
  | cons i t ih =>
    simp only [List.foldl_cons]
    have h1 : ∃ l, (RevealLoop.revealOne g i).evs = g.evs ++ l := by
      unfold RevealLoop.revealOne; split
      · exact ⟨[], by simp⟩
      · exact ⟨_, rfl⟩
    obtain ⟨l1, e1⟩ := h1
    obtain ⟨l2, e2⟩ := ih (RevealLoop.revealOne g i)
    exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

/-- the trigger step's game keeps the log of the move and only adds to it -/
theorem postMove_pre (g : Game) (n0 : Nat) : ∃ l, (EnterTF.postMove g n0).evs = g.evs ++ l :=
  revealAll_pre g

/-- the attack declaration move logs exactly its declaration events after the log it started from
(tapping attackers logs nothing) -/
theorem attack_logs (R : Rules) (ctr cpy dest tgt legal X) (ap : Nat) (as : List (Nat × ATgt)) (cc : CC) :
    ∃ l, ((CMove.attackAt ap as).apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l ∧
      ∀ e ∈ declEvs (.attackAt ap as) cc ((CMove.attackAt ap as).apply0 R ctr cpy dest tgt legal X cc), e ∈ l := by
  refine ⟨declEvs (.attackAt ap as) cc ((CMove.attackAt ap as).apply0 R ctr cpy dest tgt legal X cc), ?_, fun e he => he⟩
  show (if (declEvs (.attackAt ap as) cc _).isEmpty then _ else _) = _
  split
  · rename_i h; simp only [List.isEmpty_iff] at h; rw [h, List.append_nil]; rfl
  · rfl

/-- the block declaration move logs exactly its declaration events after the log it started from -/
theorem block_logs (R : Rules) (ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (cc : CC) :
    ∃ l, ((CMove.block dp B).apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l ∧
      ∀ e ∈ declEvs (.block dp B) cc ((CMove.block dp B).apply0 R ctr cpy dest tgt legal X cc), e ∈ l := by
  refine ⟨declEvs (.block dp B) cc ((CMove.block dp B).apply0 R ctr cpy dest tgt legal X cc), ?_, fun e he => he⟩
  show (if (declEvs (.block dp B) cc _).isEmpty then _ else _) = _
  split
  · rename_i h; simp only [List.isEmpty_iff] at h; rw [h, List.append_nil]; rfl
  · rfl

/-- the input's own announcement steps only add to the log -/
theorem prep_pre (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (gr : (Nat × Nat) → List Nat) (cc : CC) (es : List Event) :
    ∃ l, (annW tgt legal (tchPrune gr (withEvs cc es))).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l := by
  refine ⟨es ++ (annEvs tgt legal (tchPrune gr (withEvs cc es)).c.ps.s ++ triggerDilemmaEvents (tchPrune gr (withEvs cc es)).c.ps.s), ?_⟩
  show (tchPrune gr (withEvs cc es)).c.ps.s.g.evs ++ (annEvs tgt legal _ ++ triggerDilemmaEvents _) = _
  simp [tchPrune, withEvs, setGame]

/-- THEOREM (508.1m, 509.1i, 603.2, 603.3, 508.2, 508.2b, 509.2a): every event a declaration move logs
is read by the input's first trigger step: a triggered keyword / inherent trigger it matches (not
"only once each turn", intervening-if true, still puttable) is on the stack when that round ends,
i.e. before the active player gets priority -/
theorem decl_triggers (R : Rules) (ctr cpy dest tgt legal X) (ap : Nat) (m : CMove) (cc : CC)
    (l : List Event) (hl : (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l)
    (e : Event) (he : e ∈ l) (w : Waiting (Nat × Nat))
    (hk : let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
      w ∈ tabFires (lookIn cc.c.ps.s.g (GameValidAll.phEnd (EnterTF.postMove cc1.c.ps.s.g cc.c.ps.s.g.evs.length)) e) e)
    (ho : R.tonce w.ab = false)
    (hi : let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
      cc1.c.ps.s.wif w.ab (GameValidAll.phEnd (EnterTF.postMove cc1.c.ps.s.g cc.c.ps.s.g.evs.length)) = true)
    (hw : let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
      let s := (trigC R.abil R.tmore R.tonce cc.c.ps.s.g cc1).c.ps.s
      s.wlegal (lay (sbaFix (wsys R.abil).toSBASys s).tyOf (sbaFix (wsys R.abil).toSBASys s).ty
        (sbaFix (wsys R.abil).toSBASys s).pt (sbaFix (wsys R.abil).toSBASys s).g) w.ab = true) :
    let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
    ∃ top, w.ab ∈ top ∧ (fcRound R ctr cpy dest tgt legal X ap cc cc1).c.ps.s.stack =
      top ++ (sbaFix (wsys R.abil).toSBASys (trigC R.abil R.tmore R.tonce cc.c.ps.s.g cc1).c.ps.s).stack := by
  intro cc1
  obtain ⟨l1, e1⟩ := prep_pre tgt legal R.trinst (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))
  obtain ⟨l2, e2⟩ := postMove_pre cc1.c.ps.s.g cc.c.ps.s.g.evs.length
  have hin : e ∈ (EnterTF.postMove cc1.c.ps.s.g cc.c.ps.s.g.evs.length).evs.drop cc.c.ps.s.g.evs.length := by
    rw [e2]
    show e ∈ List.drop _ ((annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) _))).c.ps.s.g.evs ++ l2)
    rw [e1, hl]
    simp only [List.append_assoc, List.drop_left]
    exact List.mem_append_left _ he
  exact kt_round_stacks R ctr cpy dest tgt legal X ap cc cc1 e w hin hk ho hi hw

end CR.CovW3_K02b

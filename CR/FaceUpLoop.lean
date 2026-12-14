import CR.GameValidAllP5
import CR.FaceDown
/-!
# 116.2b / 708.8 / 702.37e: turning a face-down permanent face up is a special action of the loop (R21)

R21 hub edit: loop input `FIn.up pl i` (GameValidAllP1), accepted by `fcstep` only while a player
holds priority (not in a step with no priority) when pl is the priority holder (116.2b "any time
they have priority") and `upOK` holds: i is on the battlefield, controlled by pl, recorded face down
in `Game.down` (708), and `Rules.mayUp` says its own turn-face-up procedure is available and paid
(702.37e morph / 702.168d disguise / 701.40b manifest / 701.58b cloak: card data + payment choice).
The action is `upG` (= `Gm.turnUp` of CR/FaceDown): no zone change, no new object, no event, no
stack entry (116.2b/708.8), followed by the usual SBA/trigger check (117.5); pl keeps priority
(116.3: the holder is not changed).
-/
namespace CR.FaceUpLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- the loop's face-up edit is the face-down module's turnUp on the face-down record -/
theorem upG_eq_turnUp (g : Game) (i : Nat) : (upG g i).down = (Gm.turnUp g i).down := rfl

/-- 708.8: same objects in the same zones (no zone change, so no new object, 400.7) and no event (no ETB) -/
theorem upG_objs (g : Game) (i : Nat) :
    (upG g i).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧ (upG g i).evs = g.evs :=
  ⟨stampG_idz g i, rfl⟩

/-- 613.7f: turning face up gives the same permanent the current timestamp. -/
theorem upG_ts (g : Game) (o : GO) (ho : o ∈ g.objs) :
    revealUp g o ∈ (upG g o.p.id).objs ∧ (revealUp g o).p.ts = g.fresh := by
  refine ⟨?_, rfl⟩
  simp only [upG, StickerClock.renew, stampG, List.mem_map]
  exact ⟨o, ho, by simp⟩

/-- 712.12a: the permanent that turns face up has no back-face marker. -/
theorem upG_front (g : Game) (i : Nat) : (upG g i).tback.any (·.1 == i) = false := by
  simp only [upG, StickerClock.renew, List.any_eq_false, List.mem_filter]
  intro row mem
  simpa using mem.2

/-- An uncopied double-faced card reveals the front-face name supplied by its card data. -/
theorem revealUp_front_name (g : Game) (o : GO) (front : SB.Perm)
    (dfc : o.lay = Lay.tdfc ∨ o.lay = Lay.mdfc)
    (uncopied : o.cvo = none) (printed : o.nrm = some front) :
    (revealUp g o).p.name = front.name := by
  rcases dfc with h | h <;> simp [revealUp, h, uncopied, frontValues, nrmP, printed, wear]

/-- Any later face-up action starts at a strictly greater timestamp. -/
theorem upG_fresh (g : Game) (i : Nat) : g.fresh < (upG g i).fresh :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (upG_fresh_le g i)

theorem upG_ts_other (g : Game) (i : Nat) (o : GO) (ho : o ∈ (upG g i).objs) (h : o.p.id ≠ i) : o ∈ g.objs := by
  simp only [upG, StickerClock.renew, stampG, List.mem_map] at ho
  obtain ⟨x, hx, e⟩ := ho
  by_cases hi : x.p.id = i
  · simp only [hi, beq_self_eq_true, if_true] at e
    exact (h (e ▸ (revealUp_kept g x).1.trans hi)).elim
  · simp [hi] at e; exact e ▸ hx

/-- 708.8: after the action i is no longer face down -/
theorem upG_up (g : Game) (i : Nat) : (upG g i).down.any (·.1 == i) = false := by
  simp only [upG, StickerClock.renew, List.any_eq_false, List.mem_filter]
  intro x hx; simpa using hx.2

/-- other face-down permanents stay face down with the same profile -/
theorem upG_other (g : Game) (i j : Nat) (h : j ≠ i) : downOf (upG g i) j = downOf g j := by
  have key : ∀ l : List (Nat × (Int × Int) × Nat),
      (l.filter (·.1 != i)).find? (·.1 == j) = l.find? (·.1 == j) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x.1 = j
      · have : x.1 ≠ i := by omega
        simp [List.filter_cons, List.find?_cons, hx, this, h]
      · have hij' : (i == j) = false := by simp; omega
        by_cases hi : x.1 = i <;> simp [List.filter_cons, List.find?_cons, hx, hi, ih, hij']
  simp only [downOf, upG, StickerClock.renew, key]

/-- 708.8 with 708.2: turned face up, its base characteristics are the printed ones again -/
theorem up_printed (base : Nat → Int × Int) (g : Game) (i : Nat) : baseFD base (upG g i) i = base i :=
  up_base base g i

/-- 116.2b: the action uses no stack: the board edit leaves the stack and the priority holder as they are -/
theorem up_no_stack (c : CS) (i : Nat) :
    (setGame (upG c.ps.s.g i) c).ps.s.stack = c.ps.s.stack ∧ (setGame (upG c.ps.s.g i) c).ps.holder = c.ps.holder :=
  ⟨rfl, rfl⟩

/-- the loop's step on `FIn.up` while players have priority -/
theorem fcstep_up (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.up pl i) =
      if seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl && upOK R s.cc.c.ps.s.g pl i && (upPay R s.cc.c pl i).isSome then
        { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                         { s.cc with c := setGame (upG s.cc.c.ps.s.g i (R.upChoice s.cc.c.ps.s.g i)) (upPaid R s.cc.c pl i) } }
      else s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]

/-- 116.2b: a player without priority can't turn anything face up -/
theorem up_needs_priority (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hp : seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl = false) : fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  have : (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl) = false := by simpa using hp
  simp [this]

/-- 702.37e: only a permanent recorded face down can be turned face up -/
theorem up_needs_down (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hn : s.cc.c.ps.s.g.down.any (·.1 == i) = false) : fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  simp [upOK, hn]

/-- 702.37e: only its controller turns it face up, and only on the battlefield -/
theorem up_needs_control (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hn : ∀ o ∈ s.cc.c.ps.s.g.objs, o.p.id = i → onBf o = true → o.p.ctrl ≠ pl) :
    fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  have : s.cc.c.ps.s.g.objs.any (fun o => o.p.id == i && onBf o && o.p.ctrl == pl) = false := by
    rw [List.any_eq_false]; intro o ho hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hn o ho hc.1.1 hc.1.2 hc.2
  simp [upOK, this]

/-- 702.37e: no available (or unpaid) procedure, no turning face up -/
theorem up_needs_procedure (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hm : R.mayUp s.cc.c.ps.s.g i = false) : fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  simp [upOK, hm]

end CR.FaceUpLoop

import CR.KwDaybound
import CR.GameLeaveAll
/-!
# 702.145c/f, 703.4b on the loop: daybound/nightbound permanents transform as the untap step begins (R34, GAPS 341)

The loop checks day/night at each turn change (502.2, fcstep: FC.dn := dayNightCheck ...) and hands that
value to the steps it enters (skipX: RCtx.dnNow). Entering the untap step, after the phasing event and
untapping (703.4a-c), `dnEnter` turns over the permanents the card data `RCtx.dnFlipL` names for that
day/night. With the daybound/nightbound data of CR/KwDaybound (`dnX`: dnFlipL := toFlip db nb):
* the transforms are exactly KwDaybound's dnFlip (TransformLoop.turnOverG for each, bookkeeping only)
* at night every front-face-up daybound permanent on the battlefield is back face up afterwards
  (702.145c), at day every back-face-up nightbound permanent is front face up afterwards (702.145f),
  and a permanent with neither keeps its face (702.145b/e)
* in any other step nothing is transformed by these rules
702.145d/g: after every input the loop (lstep) applies the "any time" check RCtx.dnBecome (= KwDaybound.becomes
with dnX) to FC.dn: becomes_day, becomes_night, stays. Residual (GAPS 341): "any time" (702.145c/f) between untap
steps is not applied (transforms happen as the untap step begins).
-/
namespace CR.DayNightLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.TransformLoop CR.DayNightPrev CR.KwDaybound CR.GameLeaveAll

/-- the loop context with the daybound/nightbound card data -/
def dnX (X : RCtx) (db nb : GO → Bool) : RCtx :=
  { X with dnFlipL := fun dn g => toFlip db nb g dn, dnBecome := fun g dn => becomes db nb g dn }

/-- Ordinary daybound and nightbound faces share the live keyword reader
used by the prohibition on other transform effects. -/
def withBoundFaces (X : RCtx) : RCtx :=
  let daybound := fun (g : Game) (o : GO) => (kwP6 g o).any (·.1 == dayboundFlag)
  let nightbound := fun (g : Game) (o : GO) => (kwP6 g o).any (·.1 == nightboundFlag)
  { X with
    dnFlipL := fun dn g => toFlip (daybound g) (nightbound g) g dn
    dnBecome := fun g dn => becomes (daybound g) (nightbound g) g dn }

/-- THEOREM: outside the untap step the day/night rules transform nothing -/
theorem other_step (X : RCtx) (p : TurnPos) (g : Game) (h : p.step ≠ .untap) : dnEnter X p g = g := by
  simp [dnEnter, flipT, h]

/-- THEOREM (702.145b/c, 703.4b): the day/night the untap step sees is the one fcstep checks at the turn change -/
theorem step_sees_check (R : Rules) (s : FC) (X : RCtx) :
    (skipX R s X).dnNow = dayNightForStep R s := by
  unfold skipX; split <;> rfl

theorem shared_day_becomes_night (g : Game) (active count : Nat)
    (shared : teamTurns g = true) :
    dayNightCheck g active count (some .day) = some .night ↔ teamTurnCasters g active = [] := by
  simp [dayNightCheck, shared]

theorem shared_night_becomes_day (g : Game) (active count : Nat)
    (shared : teamTurns g = true) :
    dayNightCheck g active count (some .night) = some .day ↔
      ∃ caster ∈ teamTurnCasters g active, 2 ≤ (teamTurnCasters g active).count caster := by
  have matchAny := List.any_eq_true (l := teamTurnCasters g active)
    (p := fun caster => decide (2 ≤ (teamTurnCasters g active).count caster))
  by_cases matched : (teamTurnCasters g active).any
      (fun caster => decide (2 ≤ (teamTurnCasters g active).count caster)) = true
  · simp [dayNightCheck, shared, matched]
    simpa using matchAny.mp matched
  · simp [dayNightCheck, shared, matched]
    intro caster member
    exact Nat.lt_of_not_ge (fun enough => matched (matchAny.mpr ⟨caster, member, decide_eq_true enough⟩))

theorem shared_no_designation (g : Game) (active count : Nat) (shared : teamTurns g = true) :
    dayNightCheck g active count none = none := by
  simp [dayNightCheck, shared]

theorem flipT_eq : ∀ (l : List Nat) (g : Game),
    flipT l g.tback = (l.foldl (fun h i => turnOverG true h i) g).tback
  | [], _ => rfl
  | i :: l, g => by
    have e : flipT (i :: l) g.tback = flipT l (turnOverG true g i).tback := by
      show flipT l (if g.tback.any (·.1 == i) then g.tback.filter (·.1 != i) else (i, 1) :: g.tback) = _
      unfold turnOverG backUp
      by_cases hb : g.tback.any (·.1 == i) = true <;> simp [hb]
    rw [e, List.foldl_cons]
    exact flipT_eq l _

/-- THEOREM (702.145c/f): entering the untap step, the transforms are exactly KwDaybound.dnFlip of the day/night -/
theorem untap_is_dnFlip (X : RCtx) (db nb : GO → Bool) (p : TurnPos) (g : Game) (h : p.step = .untap) :
    (dnEnter (dnX X db nb) p g).tback = (dnFlip db nb X.dnNow g).tback ∧
    (dnEnter (dnX X db nb) p g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [dnEnter, h, if_true]
  exact ⟨flipT_eq _ g, dnTf_idz _ _ g⟩

/-- turning over a list without repeats: listed ones change face exactly once, others keep theirs -/
theorem flipT_any : ∀ (l : List Nat) (tb : List (Nat × Nat)) (i : Nat), l.Nodup →
    (flipT l tb).any (·.1 == i) = (if i ∈ l then !tb.any (·.1 == i) else tb.any (·.1 == i))
  | [], tb, i, _ => by simp [flipT]
  | j :: l, tb, i, hn => by
    have hn' := List.nodup_cons.mp hn
    have ih := flipT_any l (if tb.any (·.1 == j) then tb.filter (·.1 != j) else (j, 1) :: tb) i hn'.2
    have e : flipT (j :: l) tb = flipT l (if tb.any (·.1 == j) then tb.filter (·.1 != j) else (j, 1) :: tb) := rfl
    rw [e, ih]
    by_cases hij : i = j
    · subst hij
      have hl : i ∉ l := hn'.1
      by_cases ht : tb.any (·.1 == i) = true
      · simp [hl, ht, List.any_filter]
      · simp only [Bool.not_eq_true] at ht; simp [hl, ht]
    · have hji : (j == i) = false := by simp [Ne.symm hij]
      have hk : (if tb.any (·.1 == j) then tb.filter (·.1 != j) else (j, 1) :: tb).any (·.1 == i) = tb.any (·.1 == i) := by
        split
        · simp only [List.any_filter]; congr 1; funext x
          by_cases hx : x.1 = i
          · simp [hx, Ne.symm hij, hij]
          · simp [hx]
        · simp [hji]
      rw [hk]
      by_cases hil : i ∈ l
      · rw [if_pos hil, if_pos (List.mem_cons_of_mem _ hil)]
      · rw [if_neg hil, if_neg (by simp [hij, hil])]

theorem toFlip_nodup (db nb : GO → Bool) (g : Game) (dn) (hv : (g.objs.map (·.p.id)).Nodup) :
    (toFlip db nb g dn).Nodup := by
  unfold toFlip
  exact List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hv

/-- THEOREM (702.145c on the loop): entering the untap step at night, a front-face-up daybound permanent
on the battlefield (after phasing and untapping) is back face up -/
theorem night_transforms (X : RCtx) (db nb : GO → Bool) (p : TurnPos) (g : Game) (o : GO)
    (h : p.step = .untap) (hn : X.dnNow = some .night) (hv : (g.objs.map (·.p.id)).Nodup)
    (ho : o ∈ g.objs) (hb : onBf o = true) (hd : db o = true) (hf : backUp g o.p.id = false)
    (hu : faceTurnPermitted g o.p.id = true) :
    backUp (dnEnter (dnX X db nb) p g) o.p.id = true := by
  have hm := flip_night db nb g o ho hb hd hf
  unfold backUp at hf ⊢
  simp only [dnEnter, h, if_true, dnX, hn, dnTf, tfApply]
  rw [flipT_any _ _ _ (List.Nodup.sublist List.filter_sublist (toFlip_nodup db nb g _ hv)),
    if_pos (List.mem_filter.mpr ⟨hm, by simp [hu]⟩), hf]; rfl

/-- THEOREM (702.145f on the loop): entering the untap step at day, a back-face-up nightbound permanent
on the battlefield is front face up -/
theorem day_transforms (X : RCtx) (db nb : GO → Bool) (p : TurnPos) (g : Game) (o : GO)
    (h : p.step = .untap) (hn : X.dnNow = some .day) (hv : (g.objs.map (·.p.id)).Nodup)
    (ho : o ∈ g.objs) (hb : onBf o = true) (hnb : nb o = true) (hf : backUp g o.p.id = true)
    (hu : faceTurnPermitted g o.p.id = true) :
    backUp (dnEnter (dnX X db nb) p g) o.p.id = false := by
  have hm := flip_day db nb g o ho hb hnb hf
  unfold backUp at hf ⊢
  simp only [dnEnter, h, if_true, dnX, hn, dnTf, tfApply]
  rw [flipT_any _ _ _ (List.Nodup.sublist List.filter_sublist (toFlip_nodup db nb g _ hv)),
    if_pos (List.mem_filter.mpr ⟨hm, by simp [hu]⟩), hf]; rfl

/-- THEOREM (702.145b/e): a permanent with neither ability keeps its face -/
theorem others_keep (X : RCtx) (db nb : GO → Bool) (p : TurnPos) (g : Game) (o : GO)
    (hv : (g.objs.map (·.p.id)).Nodup) (ho : o ∈ g.objs) (hd : db o = false) (hnb : nb o = false)
    (hu : ∀ o' ∈ g.objs, o'.p.id = o.p.id → o' = o) :
    backUp (dnEnter (dnX X db nb) p g) o.p.id = backUp g o.p.id := by
  unfold backUp
  simp only [dnEnter, dnX, dnTf, tfApply]
  split
  · rw [flipT_any _ _ _ (List.Nodup.sublist List.filter_sublist (toFlip_nodup db nb g _ hv)),
      if_neg (fun h => flip_other db nb g _ o ho hd hnb hu (List.mem_filter.mp h).1)]
  · simp [flipT]


/-! ## 702.145d/g: becoming day or night (lstep, after every input) -/

/-- THEOREM (702.145d/g): every input the loop accepts ends with the "any time" day/night check -/
theorem lstep_checks (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn)
    (h : (gameOver R.table.n s || (needProt s && !i.isProt)) = false) :
    ∃ t, lstep R ctr cpy dest tgt legal X a s i = annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X t)) := by
  unfold lstep; rw [if_neg (by simp [h])]; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- THEOREM (702.145d): neither day nor night and a daybound permanent on the battlefield: it becomes day -/
theorem becomes_day (X : RCtx) (db nb : GO → Bool) (t : FC) (hn : t.dn = none)
    (hb : t.cc.c.ps.s.g.objs.any (fun o => onBf o && db o) = true) :
    (dnFC (dnX X db nb) t).dn = some .day := by
  show becomes db nb t.cc.c.ps.s.g t.dn = _
  rw [hn]; exact dn_db db nb _ hb

/-- THEOREM (702.145g): neither, no daybound permanent, a nightbound one: it becomes night -/
theorem becomes_night (X : RCtx) (db nb : GO → Bool) (t : FC) (hn : t.dn = none)
    (h0 : t.cc.c.ps.s.g.objs.any (fun o => onBf o && db o) = false)
    (hb : t.cc.c.ps.s.g.objs.any (fun o => onBf o && nb o) = true) :
    (dnFC (dnX X db nb) t).dn = some .night := by
  show becomes db nb t.cc.c.ps.s.g t.dn = _
  rw [hn]; exact dn_nb db nb _ h0 hb

/-- THEOREM (732, 502.2): once it is day or night, the "any time" check keeps it; only the turn check changes it -/
theorem stays (X : RCtx) (db nb : GO → Bool) (t : FC) (d : DN) (hn : t.dn = some d) :
    (dnFC (dnX X db nb) t).dn = some d := by
  show becomes db nb t.cc.c.ps.s.g t.dn = _
  rw [hn]; rfl

/-- THEOREM: the check changes no object's id or zone (R37: characteristics and timestamp of the transformed
ones do change, dnTf), no stack entry and no turn position; an attacker or blocker is kept unless it stopped
being a creature on the battlefield (506.4, prune) -/
theorem check_only_dn (X : RCtx) (t : FC) :
    (dnFC X t).cc.c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) = t.cc.c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (dnFC X t).cc.c.ps.s.stack = t.cc.c.ps.s.stack ∧ (dnFC X t).cc.atk = t.cc.atk.filter (onBfId (dnFC X t).cc.c.ps.s.g) ∧ (dnFC X t).pos = t.pos :=
  ⟨dnTf_idz _ _ _, rfl, rfl, rfl⟩

/-- THEOREM (702.145c/f "any time", R35): after every accepted input the transforms are exactly
KwDaybound.dnFlip of the day/night the check leaves -/
theorem anytime_is_dnFlip (X : RCtx) (db nb : GO → Bool) (t : FC) :
    (dnFC (dnX X db nb) t).cc.c.ps.s.g.tback =
      (dnFlip db nb (becomes db nb t.cc.c.ps.s.g t.dn) t.cc.c.ps.s.g).tback :=
  flipT_eq _ t.cc.c.ps.s.g

/-- THEOREM (702.145c "any time it's night", R35): when the check leaves it night, a front-face-up daybound
permanent on the battlefield (e.g. one that entered during the night) is back face up after the input -/
theorem anytime_night (X : RCtx) (db nb : GO → Bool) (t : FC) (o : GO)
    (hn : becomes db nb t.cc.c.ps.s.g t.dn = some .night) (hv : (t.cc.c.ps.s.g.objs.map (·.p.id)).Nodup)
    (ho : o ∈ t.cc.c.ps.s.g.objs) (hb : onBf o = true) (hd : db o = true) (hf : backUp t.cc.c.ps.s.g o.p.id = false)
    (hu : faceTurnPermitted t.cc.c.ps.s.g o.p.id = true) :
    backUp (dnFC (dnX X db nb) t).cc.c.ps.s.g o.p.id = true := by
  have hm := flip_night db nb _ o ho hb hd hf
  unfold backUp at hf ⊢
  show (flipT ((toFlip db nb t.cc.c.ps.s.g (becomes db nb t.cc.c.ps.s.g t.dn)).filter
    (fun i => faceTurnPermitted t.cc.c.ps.s.g i)) t.cc.c.ps.s.g.tback).any _ = true
  rw [hn, flipT_any _ _ _ (List.Nodup.sublist List.filter_sublist (toFlip_nodup db nb _ _ hv)),
    if_pos (List.mem_filter.mpr ⟨hm, by simp [hu]⟩), hf]; rfl

/-- THEOREM (702.145f "any time it's day", R35): when the check leaves it day, a back-face-up nightbound
permanent on the battlefield is front face up after the input -/
theorem anytime_day (X : RCtx) (db nb : GO → Bool) (t : FC) (o : GO)
    (hn : becomes db nb t.cc.c.ps.s.g t.dn = some .day) (hv : (t.cc.c.ps.s.g.objs.map (·.p.id)).Nodup)
    (ho : o ∈ t.cc.c.ps.s.g.objs) (hb : onBf o = true) (hnb : nb o = true) (hf : backUp t.cc.c.ps.s.g o.p.id = true)
    (hu : faceTurnPermitted t.cc.c.ps.s.g o.p.id = true) :
    backUp (dnFC (dnX X db nb) t).cc.c.ps.s.g o.p.id = false := by
  have hm := flip_day db nb _ o ho hb hnb hf
  unfold backUp at hf ⊢
  show (flipT ((toFlip db nb t.cc.c.ps.s.g (becomes db nb t.cc.c.ps.s.g t.dn)).filter
    (fun i => faceTurnPermitted t.cc.c.ps.s.g i)) t.cc.c.ps.s.g.tback).any _ = false
  rw [hn, flipT_any _ _ _ (List.Nodup.sublist List.filter_sublist (toFlip_nodup db nb _ _ hv)),
    if_pos (List.mem_filter.mpr ⟨hm, by simp [hu]⟩), hf]; rfl


/-- THEOREM (502.2, 703.4b): when the loop enters the untap step, the day/night it stores (FC.dn) is the
one it handed to that step's transforms -/
theorem stored_is_used (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn)
    (hs : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hu : (advStepX R (skipX R s X) a (fsOf s)).pos.step = .untap)
    (takesUntap : skipsAt R a (fsOf s) = false) :
    (fcstep R ctr cpy dest tgt legal X a s i).dn = (skipX R s X).dnNow := by
  rw [step_sees_check]
  simp [fcstep, hs, hh, hu, takesUntap]

/-- A singleton untap phase within the current turn changes no turn
counter, cast count, activation count, or day/night designation. -/
theorem added_untap_keeps_turn (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (closed : s.cc.c.ps.stepDone = true) (noDiscard : holdC R s = false)
    (sameTurn : (advStepX R (skipX R s X) a (fsOf s)).pos.turn = s.pos.turn)
    (sameNextTurn : (pnext R false (fsOf s)).turn = s.pos.turn) :
    let next := fcstep R ctr cpy dest tgt legal X a s i
    next.turnNo = s.turnNo ∧ next.casts = s.casts ∧ next.acts = s.acts ∧ next.dn = s.dn := by
  simp [fcstep, closed, noDiscard, sameTurn, dayNightForStep, sameNextTurn]

end CR.DayNightLoop

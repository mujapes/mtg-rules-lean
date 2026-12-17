import CR.ReplGame
import CR.GameValidAllP4
/-!
# Core item 2: CR 614-616 as theorems on the loop's ONE replacement step

Every statement is about `ReplGame.replG` / `ReplGame.evT` on the game's own rows (`ReplGame.rows`:
the stored rows of ext 70 and the rules' regeneration / shield rows), for every game; the loop's effect
table uses the same replacement step on the card data’s effects. The unrestricted case is
`effLoop_replT`, and configured influence adds recipient checks.
-/
namespace CR.ReplRules
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.ReplOne CR.ReplGame

/-- THEOREM (reachability): the loop resolves every stack entry with the one replacement step around the
card data's effect -/
theorem effLoop_replT (s : FC) (R : Rules) (k : Nat × Nat)
    (unlimited : effectRangeController s k = none) :
    effLoop s R k = protectSiegeDefeat s.cc.c.ps.s (replT (PlayerControl.routeChoices (effLoop0 s R k))) := by
  rw [effLoop, replaceLoopEffect_without_range s k (PlayerControl.routeChoices (effLoop0 s R k)) unlimited]

/-! ## cands: the lowest tier among the applicable rows -/

theorem foldl_min_le : ∀ (l : List Nat) (i : Nat), l.foldl min i ≤ i ∧ ∀ x ∈ l, l.foldl min i ≤ x
  | [], i => ⟨Nat.le_refl _, by simp⟩
  | y :: ys, i => by
    have ih := foldl_min_le ys (min i y)
    refine ⟨Nat.le_trans ih.1 (Nat.min_le_left _ _), ?_⟩
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
    · exact Nat.le_trans ih.1 (Nat.min_le_right _ _)
    · exact ih.2 x hx

theorem foldl_min_mem : ∀ (l : List Nat) (i : Nat), l.foldl min i = i ∨ l.foldl min i ∈ l
  | [], i => .inl rfl
  | y :: ys, i => by
    rcases foldl_min_mem ys (min i y) with h | h
    · simp only [List.foldl_cons]; rw [h]
      rcases Nat.le_total i y with hl | hl
      · exact .inl (Nat.min_eq_left hl)
      · exact .inr (by rw [Nat.min_eq_right hl]; simp)
    · exact .inr (by simp [h])

variable {ε : Type}

theorem mem_cands {rs : List (Rep ε)} {e : ε} {c : Rep ε} (h : c ∈ cands rs e) : c ∈ rs ∧ c.applies e = true := by
  unfold cands at h; simp only [List.mem_filter] at h; exact ⟨h.1.1, h.1.2⟩

/-- 616.1: every candidate is of the lowest tier among ALL applicable replacement effects -/
theorem cands_lowest {rs : List (Rep ε)} {e : ε} {c : Rep ε} (h : c ∈ cands rs e) :
    ∀ r ∈ rs, r.applies e = true → c.tier ≤ r.tier := by
  intro r hr ha
  unfold cands at h; simp only [List.mem_filter, beq_iff_eq] at h
  rw [h.2]
  exact (foldl_min_le _ _).2 _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ha⟩, rfl⟩)

/-- 616.1: if any replacement effect applies, there is a candidate (the step never stalls) -/
theorem cands_ne {rs : List (Rep ε)} {e : ε} (h : ∃ r ∈ rs, r.applies e = true) : cands rs e ≠ [] := by
  obtain ⟨r, hr, ha⟩ := h
  unfold cands; simp only
  generalize hap : rs.filter (·.applies e) = app
  have hm : r ∈ app := hap ▸ List.mem_filter.mpr ⟨hr, ha⟩
  cases app with
  | nil => simp at hm
  | cons a as =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some, List.map_cons]
    intro hn
    have hmem : ((a :: as).map (·.tier)).foldl min a.tier ∈ (a :: as).map (·.tier) := by
      rcases foldl_min_mem ((a :: as).map (·.tier)) a.tier with e1 | e1
      · rw [e1]; simp
      · exact e1
    obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hmem
    have : x ∈ (a :: as).filter (fun r => r.tier == ((a :: as).map (·.tier)).foldl min a.tier) :=
      List.mem_filter.mpr ⟨hx, by simp [hxt]⟩
    simp only [List.map_cons] at this
    rw [hn] at this; simp at this

/-! ## the step on the game -/

theorem getD_mem {α : Type} (c : α) (cs : List α) (i : Nat) : (c :: cs).getD i c ∈ c :: cs := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (c :: cs)[i]? with
  | none => simp
  | some x => exact List.mem_of_getElem? h

/-- THEOREM (616.1, 616.1f, 616.2): one step of the game's replacement loop. Among the applicable rows of the
LOWEST tier the affected player (`who`: the player, or the controller of the affected object) picks one
through the loop's choice input Game.picks; it is applied, it is gone for this event (614.5), and the
REMAINING rows are checked again against the MODIFIED event (a row that did not apply before may apply
now, 616.2), until none applies -/
theorem replG_step (g : Game) (e : REv) (c : Rep REv) (cs : List (Rep REv)) (hc : cands (rows g) e = c :: cs) (ordinary : attractionRule g e = none) :
    ∃ n, replG g e =
      (let r := (c :: cs).getD (pickG g (c :: cs) e) c
       match r.rewrite e with
       | none => none
       | some e' => (replaceF (pickG g) n ((rows g).filter (·.tag != r.tag)) e').1) := by
  have hl : (rows g).length ≠ 0 := by
    intro h0; have := (mem_cands (hc ▸ List.mem_cons_self : c ∈ cands (rows g) e)).1
    rw [List.length_eq_zero_iff.mp h0] at this; simp at this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hl
  refine ⟨n, ?_⟩
  rw [replG_ordinary _ _ ordinary]
  unfold repl replace; rw [hn]; simp only [replaceF, hc]
  cases ((c :: cs).getD (pickG g (c :: cs) e) c).rewrite e <;> rfl

/-- THEOREM (614.5 on the game): each row is used at most once on an event: what is left is a sublist of
the game's rows -/
theorem rows_once (g : Game) (e : REv) : (repl (pickG g) (rows g) e).2.Sublist (rows g) := repl_once _ _ _

/-- THEOREM (614.1 / 614.6 bridge): with no applicable row the event happens unchanged -/
theorem replG_none (g : Game) (e : REv) (h : ∀ r ∈ rows g, r.applies e = false)
    (intrinsic : attractionInactive g e = true) : replG g e = some e :=
  (idleReplacements g e h intrinsic).1

/-- THEOREM (614.17 can't happen, 615.1 prevention, 614.10 skip as a replacement by nothing): when a row
applies and every lowest-tier candidate replaces the event by nothing, the event does not happen -/
theorem replG_cant (g : Game) (e : REv) (ha : ∃ r ∈ rows g, r.applies e = true)
    (hn : ∀ c ∈ cands (rows g) e, c.rewrite e = none)
    (ordinary : attractionRule g e = none) : replG g e = none := by
  cases hc : cands (rows g) e with
  | nil => exact absurd hc (cands_ne ha)
  | cons c cs =>
    obtain ⟨n, h⟩ := replG_step g e c cs hc ordinary
    rw [h]; simp only
    rw [hn _ (hc ▸ getD_mem c cs _)]

/-- THEOREM (616.1 on the game): the row applied first is applicable and of the lowest applicable tier -/
theorem first_lowest (g : Game) (e : REv) (c : Rep REv) (cs : List (Rep REv)) (hc : cands (rows g) e = c :: cs) :
    let r := (c :: cs).getD (pickG g (c :: cs) e) c
    r ∈ rows g ∧ r.applies e = true ∧ ∀ x ∈ rows g, x.applies e = true → r.tier ≤ x.tier := by
  intro r
  have hm : r ∈ cands (rows g) e := hc ▸ getD_mem c cs _
  exact ⟨(mem_cands hm).1, (mem_cands hm).2, cands_lowest hm⟩

/-! ## 616.1a-e: the tiers are the rules' -/

/-- THEOREM (616.1a / 614.15): a self-replacement row is of the first tier; no other stored row is -/
theorem tier_self (r : RRow) : tierOf r = 0 ↔ r.self = true := by
  unfold tierOf; by_cases h1 : r.self = true <;> simp [h1] <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- THEOREM (616.1b): a control-on-entry row (act 9) comes before every row of 616.1c-e (not self, not control, not can't) -/
theorem tier_control (r r' : RRow) (h : r.self = false) (hc : r.act = 9) (h' : r'.self = false) (hc' : r'.act ≠ 9) (hk : r'.act ≠ 11) :
    tierOf r < tierOf r' := by
  unfold tierOf; simp [h, hc, h', hc', hk]; split <;> (try split) <;> omega

/-- THEOREM (616.1a with 616.1): when a self-replacement applies, the affected player must choose among
self-replacements first -/
theorem self_first (g : Game) (e : REv) (r : Rep REv) (hr : r ∈ rows g) (ha : r.applies e = true) (h0 : r.tier = 0) :
    ∀ c ∈ cands (rows g) e, c.tier = 0 := by
  intro c hc; have := cands_lowest hc r hr ha; omega

/-- When a prohibition applies, the only eligible replacements are
self-replacements and the prohibition itself. -/
theorem prohibition_precedes_ordinary (g : Game) (event : REv) (r : RRow) (tag : Nat)
    (prohibits : r.act = 11) (ordinary : r.self = false)
    (stored : rowRep g tag r ∈ rows g) (eligible : (rowRep g tag r).applies event = true) :
    ∀ candidate ∈ cands (rows g) event, candidate.tier ≤ 1 := by
  intro candidate present
  have precedes := cands_lowest present (rowRep g tag r) stored eligible
  simpa [rowRep, tierOf, ordinary, prohibits] using precedes

/-! ## what the stored rows do (614.6, 614.8, 614.9, 614.1a, 614.16, 614.12, 615.6/615.7) -/

/-- THEOREM (614.7a): an instruction of amount 0 is no event: no stored row applies to it -/
theorem null_no_event (r : RRow) (s : Nat) (q : Prim) (h : nullP q = true) : pmatch r (.prim s q) = false := by
  simp [pmatch, h]

/-- THEOREM (615.6 / 615.7): an amount shield ("prevent the next x") on an event of amount n: n ≤ x: none of
it happens; otherwise n - x of it -/
theorem shield_amount (g : Game) (k : Nat) (r : RRow) (s : Nat) (q : Prim) (h : r.act = 1) :
    (rowRep g k r).rewrite (.prim s q) = if q.amt ≤ r.x.toNat then none else some (.prim s (q.setAmt (q.amt - r.x.toNat))) := by
  show rwT r _ = _; rw [rwT_eq r (by rw [h]; decide)]; unfold rw; rw [h]; rfl

/-- THEOREM (615.7): after the event the shield has x minus what it prevented left, and is gone at 0 -/
theorem shield_left (tr : List (Nat × Nat × Nat)) (row : List Int) (i bef aft : Nat) (r : RRow)
    (ht : tr.find? (·.1 == 3 * i) = some (3 * i, bef, aft)) (hp : parse row = some r) (h : r.act = 1) :
    wbRow tr (row, i) = if r.x - ((bef - aft : Nat) : Int) ≤ 0 then none else
      some ([r.src, if r.self then 1 else 0, r.pat, r.a, r.b, r.c, r.act,
        r.x - ((bef - aft : Nat) : Int), r.y, r.fin, if r.once then 1 else 0] ++
        r.controller.toList.map Int.ofNat) := by
  unfold wbRow; simp only [ht, hp, h, if_true]

/-- THEOREM ("the next time": a one-shot row is used up by the event it applied to) -/
theorem once_gone (tr : List (Nat × Nat × Nat)) (row : List Int) (i bef aft : Nat) (r : RRow)
    (ht : tr.find? (·.1 == 3 * i) = some (3 * i, bef, aft)) (hp : parse row = some r) (h : r.act ≠ 1) (ho : r.once = true) :
    wbRow tr (row, i) = none := by
  unfold wbRow; simp only [ht, hp, h, ho, if_false, if_true]

/-- 614.3: exhausting a stated cleanup duration removes the effect
from consideration for every subsequent event. -/
theorem expired_row_cannot_replace (g : Game) (k : Nat) (r : RRow) (event : REv)
    (duration : 0 ≤ r.fin) (expired : r.fin < (g.cleanups : Int)) :
    (rowRep g k r).applies event = false := by
  have lower : ¬ r.fin < 0 := by omega
  have different : r.fin ≠ (g.cleanups : Int) := by omega
  simp [rowRep, ReplGame.alive, lsLive, lower, different]

/-- THEOREM (614.6 / 614.1b "instead"): a zone-change replacement sends the object to its zone instead -/
theorem dest_change (g : Game) (k : Nat) (r : RRow) (i : Nat) (fr to : Zone) (m : EntM) (h : r.act = 2) :
    (rowRep g k r).rewrite (.move i fr to m) = some (.move i fr (zd r.x.toNat) m) := by show rwT r _ = _; rw [rwT_eq r (by rw [h]; decide)]; unfold rw; rw [h]; rfl

/-- THEOREM (614.9): damage redirected to another object or player -/
theorem redirect (g : Game) (k : Nat) (r : RRow) (s t n : Nat) (h : r.act = 3) :
    (rowRep g k r).rewrite (.prim s (.dmg t n)) = some (.prim s (if r.y = 1 then .dmgPl r.x.toNat n else .dmg r.x.toNat n)) := by
  show rwT r _ = _; rw [rwT_eq r (by rw [h]; decide)]; unfold rw; rw [h]; rfl

/-- THEOREM (614.1a / 614.16): an amount-modifying replacement (doubling, "that many plus one") on damage,
counters, life, tokens -/
theorem amount_mod (g : Game) (k : Nat) (r : RRow) (s : Nat) (q : Prim) (h : r.act = 4) :
    (rowRep g k r).rewrite (.prim s q) = (let m := (q.amt * r.x + r.y).toNat; if m = 0 then none else some (.prim s (q.setAmt m))) := by
  show rwT r _ = _; rw [rwT_eq r (by rw [h]; decide)]; unfold rw; rw [h]; rfl

theorem tokens_mod (g : Game) (k : Nat) (r : RRow) (pl n : Nat) (h : r.act = 4) :
    (rowRep g k r).rewrite (.create pl n) = (let m := (n * r.x + r.y).toNat; if m = 0 then none else some (.create pl m)) := by
  show rwT r _ = _; rw [rwT_eq r (by rw [h]; decide)]; unfold rw; rw [h]; rfl

/-- THEOREM (614.1c / 614.12): entering tapped, with +1/+1 counters, under a player's control (616.1b) -/
theorem enters_mods (r : RRow) (i : Nat) (fr : Zone) (m : EntM) :
    (r.act = 7 → rw r (.move i fr .battlefield m) = some (.move i fr .battlefield { m with tap := true })) ∧
    (r.act = 8 → rw r (.move i fr .battlefield m) = some (.move i fr .battlefield { m with p1 := m.p1 + r.x.toNat })) ∧
    (r.act = 9 → rw r (.move i fr .battlefield m) = some (.move i fr .battlefield { m with ctl := r.x.toNat + 1 })) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (unfold rw; rw [h]; rfl)

/-- THEOREM (614.12 on the game): an entering object whose replacements changed how it enters is moved
and then gets exactly those changes, by its new id (400.7): tapped (no tap event), +1/+1 counters put on
it (122.6), control (layer 2, 613.1b) -/
theorem enters_run (mk : Nat → Zone → EffI) (tok : Nat → EffI) (i : Nat) (fr to : Zone) (m : EntM)
    (h : ¬m.plain) :
    dkG mk tok (.move i fr to m) = .bind (mk i to) (entE m) := by
  simp only [dkG, if_neg h]

/-- THEOREM (701.19a / 614.8 regeneration, 122.1c shield counter): the rules' destruction replacements
are rows of the game's one list: a permanent with a regeneration shield made this turn has a row that
replaces its destruction by the regeneration (and one for a shield counter) -/
theorem regen_row (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true) (hr : regenerationShieldApplies g o = true) :
    regRow g o ∈ rows g ∧ (regRow g o).applies (.destroy o.p.id) = true ∧
      (regRow g o).rewrite (.destroy o.p.id) = some (.act o.p.id 0) := by
  refine ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)), ?_, rfl⟩
  show (o.p.id == o.p.id && onBf o && regenerationShieldApplies g o) = true; simp [hb, hr]

theorem shield_row (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true) (hs : o.p.ctrs.contains SB.CK.shield = true) :
    shRow o ∈ rows g ∧ (shRow o).applies (.destroy o.p.id) = true ∧
      (shRow o).rewrite (.destroy o.p.id) = some (.act o.p.id 1) := by
  refine ⟨List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩)), ?_, rfl⟩
  show (o.p.id == o.p.id && onBf o && o.p.ctrs.contains SB.CK.shield) = true; rw [hs]; simp [hb]

/-- THEOREM (701.19a): the regeneration outcome removes all damage and the deathtouch mark, taps the
permanent and uses one shield; nothing else about any object changes -/
theorem regen_does (g : Game) (i : Nat) (x : GO) (hx : x.p.id = i) (hb : onBf x = true) (hr : regAlive g.cleanups x = true) :
    actF i 0 g x = dRep g.cleanups x ∧ (dRep g.cleanups x).p.tapped = true ∧ (dRep g.cleanups x).p.damage = 0 ∧
      (dRep g.cleanups x).p.dt = false ∧ (dRep g.cleanups x).rgn = x.rgn.erase g.cleanups := by
  refine ⟨by simp [actF, hx, hb], by simp [dRep, hr], by simp [dRep, hr], by simp [dRep, hr], by simp [dRep, hr]⟩

/-! ## the one step on effects (the loop's effect table) -/

/-- THEOREM (614.1 / 614.6 on the loop): an instruction whose event a row applies to: the event read off the
game goes through the game's rows; nothing happens (replaced by nothing), the instruction as written
(unchanged), or the replaced event — never the original once replaced -/
theorem loop_event (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI) (g : Game) (e : REv) (hv : ev g = some e) :
    (evT ev dk orig).run g = match replG g e with
      | none => wbF ev g
      | some e' => if enc e' = enc e then orig.run (wbF ev g) else (dk e').run (wbF ev g) := by
  rw [evT_run, hv]; rfl

/-- THEOREM (614.11 / 121.1 on the loop): an effect's draw is one event through the one step; a row replacing
it by nothing (pat 5, act 0) means the card is not drawn; each draw of a sequence is its own event (the
remaining draws go on, 614.11b) -/
theorem draw_step (pl : Nat) : replT (.draw pl) =
    evT (fun _ => some (.draw pl)) (dkG (fun i z => .move i z) (fun _ => .draw pl)) (.draw pl) := rfl

theorem draws_each (a b : EffI) : replT (.seq a b) = .seq (replT a) (replT b) := rfl

/-- THEOREM (614.16): token creation is an event of the one step: modified amounts create that many -/
theorem token_step (p : SB.Perm) : replT (.token p) =
    .look (tokenReplacementCount p) (fun n =>
      .seq (.book (tokenCreationWriteBack p) (tokenCreationWriteBack_book p)) (rep (.token p) n)) := rfl

/-- THEOREM (701.8 / 702.12b): an indestructible permanent's destruction is no event (nothing to replace) -/
theorem indestr_no_event (g : Game) (t : Nat) (o : GO) (h : findBf g t = some o) (hi : o.p.has SB.Flag.indestr = true) :
    (replT (.destroy t rz)).run g = (EffI.destroy t rz).run g := by
  have same : (EffI.destroy t rz).run g = g := by
    simp only [EffI.run, destroyZ, h, hi, ite_true]
  change (withPhaseReturns (withExileReturns (evT _ _ _))).run g = _
  rw [same]
  apply withPhaseReturns_noChange
  apply withExileReturns_noChange
  rw [evT_run, h]
  simp only [Option.bind_some, if_pos hi]
  exact same

/-! ## the draw step's draw and combat damage (outside the effect table) -/

/-- THEOREM (504.1 / 614.11 on the loop): the draw step's draw goes through the game's rows (drawWith), except
the 103.8a skipped first draw of a two-player game -/
theorem loop_draw (R : Rules) (s : FC) (X : RCtx) (h : ¬(s.turnNo = 1 ∧ R.table.n = 2)) :
    (skipX R s X).drawR = drawWith X.drawR := by
  unfold skipX; rw [if_neg h]

/-- THEOREM (510.2 / 615 on the loop): the loop hands combat damage the card data's rows unchanged; every
combat damage event of the step reads the game's stored rows itself, stateful ones included, from the
current game and writes the used ones back (GameValidStack.damageStepR = fold of ReplDmg.primGR) -/
theorem loop_combat_rows (R : Rules) (s : FC) (X : RCtx) : (skipX R s X).reps = X.reps := by
  unfold skipX; split <;> rfl

theorem loop_combat_step (X : RCtx) (g : Game) (ds : List Nat) (asg : List (Nat × Tgt × Nat)) :
    GameValidStack.damageStepR X g ds asg =
      let events := combatDamageEvents g ds asg
      let batched := batchedLifelinkSources g events
      let dealt := events.foldl (applyCombatDamage X g batched) g
      batched.foldl (applyBatchedLifelink g (dealt.evs.drop g.evs.length)) dealt := rfl

theorem foldl_max_ge : ∀ (xs : List (Rep Prim)) (m : Nat),
    m ≤ xs.foldl (fun m r => max m (r.tag + 1)) m ∧ ∀ x ∈ xs, x.tag < xs.foldl (fun m r => max m (r.tag + 1)) m
  | [], m => ⟨Nat.le_refl _, by simp⟩
  | y :: ys, m => by
    have ih := foldl_max_ge ys (max m (y.tag + 1))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, ?_⟩
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)) ih.1
    · exact ih.2 x hx

/-- THEOREM (614.5 in combat): the game's rows never share a tag with a card-data row, so "once per event"
stays per row -/
theorem withRows_tags (xs : List (Rep Prim)) (g : Game) (sp : SB.Perm) :
    ∀ x ∈ xs, ∀ r ∈ (stateless g).map (unP (offOf xs) sp.id), x.tag ≠ r.tag := by
  intro x hx r hr
  obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
  have := (foldl_max_ge xs 0).2 x hx
  unfold unP offOf; simp only; omega

/-- THEOREM (615.3 / 615.7 on the game): after an event the game's store holds every row as the write-back
leaves it: an amount shield that applied has x minus what it prevented left and is gone at 0; one-shot rows
that applied are gone; every other row stays (the shield lasts until used up; its duration is `alive`) -/
theorem shield_game (g : Game) (tr : List (Nat × Nat × Nat)) (htr : tr ≠ []) :
    (ReplGame.wbG tr g).ext rTag = (g.ext rTag).zipIdx.filterMap (wbRow tr) ∧
    ∀ (row : List Int) (i bef aft : Nat) (r : RRow), tr.find? (·.1 == 3 * i) = some (3 * i, bef, aft) →
      parse row = some r → r.act = 1 →
      wbRow tr (row, i) = if r.x - ((bef - aft : Nat) : Int) ≤ 0 then none else
        some ([r.src, if r.self then 1 else 0, r.pat, r.a, r.b, r.c, r.act,
        r.x - ((bef - aft : Nat) : Int), r.y, r.fin, if r.once then 1 else 0] ++
        r.controller.toList.map Int.ofNat) := by
  refine ⟨?_, fun row i bef aft r ht hp h => shield_left tr row i bef aft r ht hp h⟩
  unfold ReplGame.wbG
  cases tr with
  | nil => exact absurd rfl htr
  | cons a l => simp

/-- 614.10 / 500.11: ordinary turns check the card data and replacement rows
for the active player. -/
theorem loop_skip (R : Rules) (a : Bool) (fs : FS)
    (hs : teamTurns fs.ps.s.g = false) :
    skipsAt R a fs = (R.skips (pnext R a fs) ||
      skipNow (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g (pnext R a fs).active (pnext R a fs).step) := by
  have h : teamTurns (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g = false := hs
  simp only [skipsAt, skipTeammates, h, Bool.false_eq_true, ite_false, List.any_nil, Bool.or_false,
    skipReplacement, List.find?_cons, List.find?_nil]
  split <;> simp_all

/-- THEOREM (614.10): a "skip" row (pattern 9, act 0, lasting or one-shot) that applies to player pl's step, alone among
the applicable candidates' choices, skips it -/
theorem skip_row (g : Game) (pl : Nat) (st : Step) (ha : ∃ r ∈ rows (skipRulesGame g pl), r.applies (.skip pl (ReplGame.stepCode st)) = true)
    (hn : ∀ c ∈ cands (rows (skipRulesGame g pl)) (.skip pl (ReplGame.stepCode st)), c.rewrite (.skip pl (ReplGame.stepCode st)) = none) :
    skipNow g pl st = true := by
  have h : (skipOutcome g pl (ReplGame.stepCode st)).isNone = true := by
    unfold skipOutcome replG repl replace
    cases hc : cands (rows (skipRulesGame g pl)) (.skip pl (ReplGame.stepCode st)) with
    | nil => exact absurd hc (cands_ne ha)
    | cons c cs =>
      have hl : (rows (skipRulesGame g pl)).length ≠ 0 := by
        intro h0; obtain ⟨r, hr, _⟩ := ha; rw [List.length_eq_zero_iff.mp h0] at hr; cases hr
      obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hl
      rw [hn']; simp only [replaceF, hc]
      rw [hn _ (show _ ∈ cands _ _ by rw [hc]; exact getD_mem c cs _)]; rfl
  unfold skipNow; rw [Option.isNone_iff_eq_none.mp h]; rfl

end CR.ReplRules

namespace CR.ReplRules
open CR CR.Gm CR.ReplOne CR.ReplGame

/-- THEOREM (616.1b-e, R8): the tiers of 616.1: control on entry (act 9) < enters as a copy (act 12, 616.1c) <
enters back face up (act 13, 616.1d) < every other replacement (616.1e) -/
theorem tier_order (r1 r2 r3 r4 : RRow) (h1 : r1.self = false ∧ r1.act = 9) (h2 : r2.self = false ∧ r2.act = 12)
    (h3 : r3.self = false ∧ r3.act = 13) (h4 : r4.self = false ∧ r4.act ∉ [9, 11, 12, 13]) :
    tierOf r1 < tierOf r2 ∧ tierOf r2 < tierOf r3 ∧ tierOf r3 < tierOf r4 := by
  simp at h4
  simp [tierOf, h1, h2, h3, h4]

/-- THEOREM (616.1c / 707.2, R8): a copy-on-entry row makes the entering object enter as a copy of object x -/
theorem copy_row (r : RRow) (i : Nat) (fr : Zone) (m : EntM) (h : r.act = 12) :
    rw r (.move i fr .battlefield m) = some (.move i fr .battlefield { m with cp := r.x.toNat + 1 }) := by
  unfold rw; rw [h]; rfl

/-- THEOREM (616.1d, R8): a back-face row makes the entering card enter with its back face up -/
theorem back_row (r : RRow) (i : Nat) (fr : Zone) (m : EntM) (h : r.act = 13) :
    rw r (.move i fr .battlefield m) = some (.move i fr .battlefield { m with back := true }) := by
  unfold rw; rw [h]; rfl

/-- THEOREM (616.1c/d on the run, R8): the entry modifications run after the move: the new object (by its new
id) becomes a copy of object cp - 1 (707.2, all copiable values) and its back face is up (Game.tback) -/
theorem entX_run (m : EntM) (nid : Nat) (g : Game) (hc : 0 < m.cp) (hb : m.back = true) :
    (entX m nid).run g = backF nid ((copyF nid (m.cp - 1)).run g) := by
  unfold entX; simp only [if_pos hc, hb, if_true]; rfl

end CR.ReplRules

import CR.GameLeaveAll
import CR.SeatOKP1
set_option linter.deprecated false
-- part 2 of CR.SeatOK (lines 298-574 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.SeatOK
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-! ## 120.3 damage results (primRD, the loop's damage step since R15) keep seats -/

theorem primRD_seats {n : Nat} (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) (h : Seats n g) :
    Seats n (primRD sp pick rs src g q) := by
  have hw : Seats n (wbG (replTrace pick rs q) g) := by
    intro o ho; rw [(wbG_hooks _ g).2.2.1] at ho; exact h o ho
  unfold primRD; split
  · exact h
  · split
    · exact hw
    · exact primD_seats _ _ _ _ hw

theorem primGR_seats {n : Nat} (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) (h : Seats n g) :
    Seats n (ReplDmg.primGR sp pick rs src g q) := by
  have hw : ∀ s q off tr, Seats n (ReplDmg.wbB s q off tr g) := by
    intro s q off tr; obtain ⟨e, ev, he⟩ := ReplDmg.wbB_eq s q off tr g; rw [he]; exact h
  unfold ReplDmg.primGR; split
  · exact primRD_seats _ _ _ _ _ _ h
  · split
    · exact h
    · split
      · exact hw _ _ _ _
      · exact primD_seats _ _ _ _ (hw _ _ _ _)

theorem dmgFoldD_seats {n : Nat} (X : RCtx) (g0 : Game) (batched : List Nat) :
    ∀ (l : List (Nat × Tgt × Nat)) (g : Game), Seats n g →
      Seats n (l.foldl (applyCombatDamage X g0 batched) g)
  | [], _, h => h
  | a :: l, g, h => by
    simp only [List.foldl_cons]
    exact dmgFoldD_seats X g0 batched l _ (primGR_seats _ _ _ _ g _ h)

private theorem batchedLifelink_seats {n : Nat} (base : Game) (events : List Event) :
    ∀ (sources : List Nat) (g : Game), Seats n g →
      Seats n (sources.foldl (applyBatchedLifelink base events) g)
  | [], _, h => h
  | source :: rest, g, h => by
    apply batchedLifelink_seats base events rest
    intro o found
    change o ∈ (gainFromDamage source g _ _).objs at found
    rw [gainFromDamage_objs] at found
    exact h o found

/-- 608.2b masking only drops instructions -/
theorem EffI.mask_seatOK {n : Nat} (ok okP : Nat → Bool) : ∀ (e : EffI), e.seatOK n → (e.mask ok okP).seatOK n
  | .prims _ _, _ => trivial
  | .primsK _ _, _ => trivial
  | .leave t z, _ => by unfold EffI.mask; split <;> trivial
  | .token _, he => he
  | .tokenOf _, he => he
  | .offerCopy _ _, he => by unfold EffI.mask; split; exact he; trivial
  | .prepareCopy _ _, he => he
  | .emblem _, he => he
  | .first _ _, _ => trivial
  | .move t z, _ => by unfold EffI.mask; split <;> trivial
  | .tap t on, _ => by unfold EffI.mask; split <;> trivial
  | .desig t d on, _ => by unfold EffI.mask; split <;> trivial
  | .destroy t rz, _ => by unfold EffI.mask; split <;> trivial
  | .sacrifice t rz, _ => by unfold EffI.mask; split <;> trivial
  | .attach a t, _ => by unfold EffI.mask; split <;> trivial
  | .attachP a q, _ => by unfold EffI.mask; split <;> trivial
  | .putOnto t h, _ => by unfold EffI.mask; split <;> trivial
  | .putOntoC _, _ => trivial
  | .fromOut _ _ _, he => he
  | .control t pl, he => by unfold EffI.mask; split; exact he; trivial
  | .animate t, _ => by unfold EffI.mask; split <;> trivial
  | .typeC _ _ _ _ _ _ _ _, _ => by unfold EffI.mask; split <;> trivial
  | .joinAtk _ _ _, _ => by unfold EffI.mask; split <;> trivial
  | .book _ _, _ => trivial
  | .gen _ _ _ _, _ => trivial
  | .lose _, _ => trivial
  | .delay _ _ _ _ _, _ => trivial
  | .under e _, he => ⟨EffI.mask_seatOK ok okP e he.1, he.2⟩
  | .bind e k, he => ⟨EffI.mask_seatOK ok okP e he.1, fun m => EffI.mask_seatOK ok okP (k m) (he.2 m)⟩
  | .seq a b, he => ⟨EffI.mask_seatOK ok okP a he.1, EffI.mask_seatOK ok okP b he.2⟩
  | .bottom _ _, he => he
  | .arrange _ _ _ _ _, he => he
  | .draw _, he => he
  | .choose _ _ _ _ _ _ o, he => fun i => EffI.mask_seatOK ok okP (o i) (he i)
  | .look r k, he => fun i => EffI.mask_seatOK ok okP (k i) (he i)
  | .lookToken r k, he => fun g => EffI.mask_seatOK ok okP (k (r g)) (he g)

/-! ## the SBA/trigger window, resolution, priority -/

theorem wstep_seats {n : Nat} (abil) (s : WG) (h : Seats n s.g) : Seats n (wstep abil s).g := by
  unfold wstep; split
  · exact step_seats s.g h
  · exact h

theorem setPT_seats {n : Nat} (pt) (g : Game) (h : Seats n g) : Seats n (setPT pt g) := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := mem_setPT pt g o ho
  exact h x hx

theorem setTY_seats {n : Nat} (tf ty) (g : Game) (h : Seats n g) : Seats n (setTY tf ty g) := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := mem_setTY tf ty g o ho
  exact h x hx

theorem window_seats {n : Nat} (abil) (k active : Nat) (s : WG) (h : Seats n s.g) :
    Seats n (window (wsys abil) k active s).g := by
  unfold window
  exact setPT_seats _ _ (setTY_seats _ _ _ (sbaFix_pres (wsys abil).toSBASys (fun s => Seats n s.g)
    (fun s hs => wstepL_pres abil (fun s => Seats n s.g) (fun s h => setPT_seats s.pt s.g h)
      (fun s h => setTY_seats s.tyOf s.ty s.g h)
      (fun s h => wstep_seats abil s h) s hs) s h))

theorem resolveTop_seats {n : Nat} (abil) (eff : (Nat × Nat) → WG → WG)
    (hE : ∀ x s, Seats n s.g → Seats n (eff x s).g) (k active : Nat) (s : WG) (h : Seats n s.g) :
    Seats n (resolveTopPrepared abil eff k active s).g := by
  unfold resolveTopPrepared; split
  · exact h
  · exact window_seats abil k active _ (hE _ _ h)

theorem gpass_seats {n : Nat} (t abil) (eff : (Nat × Nat) → WG → WG)
    (hE : ∀ x s, Seats n s.g → Seats n (eff x s).g) (p : PS) (h : Seats n p.s.g) :
    Seats n (gpassPrepared t abil eff p).s.g := by
  unfold gpassPrepared; split
  · exact h
  · split
    · exact h
    · exact resolveTop_seats abil eff hE _ _ _ h

theorem moveStackObj_seats {n : Nat} (g : Game) (t : Nat) (z : Zone) (h : Seats n g) : Seats n (moveStackObj g t z) := by
  unfold moveStackObj; split
  · exact h
  · rename_i o hf
    rcases entCtl_cases g o (z) with e | ⟨x, hx, e⟩   -- W1c (B5): the entry controller is the usual one or an existing object's controller
    · exact seats_filter_app g.objs t o _ (List.mem_of_find?_eq_some hf) (D_zctl o (z) _ rfl (by rw [entCopyZ_ctrl, entS_ctrl, entO_ctrl]; simp [e])) h
    · intro y hy
      simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hy
      rcases hy with ⟨hy, _⟩ | rfl
      · exact h y hy
      · refine ⟨(h o (List.mem_of_find?_eq_some hf)).1, ?_⟩
        rw [entCopyZ_ctrl, entS_ctrl, entO_ctrl]; simp [e, (h x hx).2]

theorem leaveStack_seats {n : Nat} (s : WG) (t : Nat) (z : Zone) (h : Seats n s.g) : Seats n (leaveStack s t z).g := by
  obtain ⟨x, hx⟩ := leaveStack_eq s t z
  rw [hx]; exact moveStackObj_seats (lsS s t z).g t _ h

theorem counterWG_seats {n : Nat} (s : WG) (t : Nat) (h : Seats n s.g) : Seats n (counterWG s t).g := by
  unfold counterWG; split
  · exact h
  · split <;> exact leaveStack_seats s t .graveyard h

/-- 707.10 in the loop: the copy gets the copier as owner and controller (a seated player) -/
theorem copyWG_seats {n : Nat} (s : WG) (t : Nat) (c : Option Nat) (hc : ∀ v, c = some v → v < n)
    (h : Seats n s.g) : Seats n (copyWG s t c).g := by
  unfold copyWG
  split
  · exact h
  split
  · exact h
  · rename_i o hf
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h x hx
    · have ho := h o (List.mem_of_find?_eq_some hf)
      cases hcv : c with
      | none => simp [spellCopyObject, hcv, ho.2]
      | some v => have := hc v hcv; simp [spellCopyObject, hcv, this]

private theorem copyWG_controlled_seats {n : Nat} (s : WG) (t controller : Nat)
    (seat : controller < n) (lastKnown : Bool) (h : Seats n s.g) :
    Seats n (copyWG s t (some controller) lastKnown).g := by
  unfold copyWG
  split
  · exact h
  split
  · exact h
  · intro o member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact h o old
    · exact ⟨seat, seat⟩

theorem ctlOf_seat {n : Nat} (g : Game) (i : Nat) (h : Seats n g) : ∀ v, ctlOf g i = some v → v < n := by
  intro v hv
  simp only [ctlOf, Option.map_eq_some_iff] at hv
  obtain ⟨o, ho, rfl⟩ := hv
  exact (h o (List.mem_of_find?_eq_some ho)).2

theorem effOf_seats {n : Nat} (tbl : (Nat × Nat) → EffI) (hT : ∀ y, (tbl y).seatOK n) (x) (s : WG)
    (h : Seats n s.g) : Seats n (effOf tbl x s).g :=
  EffI.run_seats (tbl x) s.g (hT x) h

theorem effC_seats {n : Nat} (tbl : (Nat × Nat) → EffI × Option Nat) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG)
    (h : Seats n s.g) : Seats n (effC tbl x s).g := by
  have h1 := effOf_seats (fun y => (tbl y).1) hT x s h
  unfold effC; split
  · exact h1
  · exact counterWG_seats _ _ h1

theorem effCC_seats {n : Nat} (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (hT : ∀ y, (tbl y).1.seatOK n)
    (x) (s : WG) (h : Seats n s.g) : Seats n (effCC tbl x s).g := by
  have h1 := effC_seats (fun y => ((tbl y).1, (tbl y).2.1)) hT x s h
  unfold effCC; split
  · refine resolveTriggeredCopies_preserves _ _ (fun t => Seats n t.g) (fun t c lastKnown found ht => ?_) h1
    obtain ⟨witness, present, role⟩ := found
    have seat := h1 witness present
    rcases role with ctrl | owner
    · exact copyWG_controlled_seats t x.1 c (ctrl ▸ seat.2) lastKnown ht
    · exact copyWG_controlled_seats t x.1 c (owner ▸ seat.1) lastKnown ht
  · exact copyWG_seats _ _ _ (ctlOf_seat _ _ h1) h1

theorem tfApply_seats {n : Nat} (g : Game) (h : Seats n g) : Seats n (tfApply g) := by
  intro x hx
  exact map_seats _ _ (keepF _ (tfO_keep g)) h x hx

theorem phApply_seats {n : Nat} (g : Game) (h : Seats n g) : Seats n (phApply g) := by
  have key : ∀ (l : List (List Nat × Bool)) (acc : List GO × List (Nat × Bool) × List Event),
      (∀ o ∈ acc.1, o.owner < n ∧ o.p.ctrl < n) → ∀ o ∈ (l.foldl (phStepF g) acc).1, o.owner < n ∧ o.p.ctrl < n := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons r rs ih =>
      intro acc ha; refine ih _ ?_
      show ∀ o ∈ (phOne { g with objs := acc.1, out := acc.2.1, evs := acc.2.2 } r).objs, o.owner < n ∧ o.p.ctrl < n
      unfold phOne; split
      · intro x hx; exact map_seats _ _ (keepF _ (fun o => ⟨by simp, by simp⟩)) ha x hx
      · intro x hx; exact map_seats _ _ (keepF _ (fun o => ⟨by simp, by simp⟩)) ha x hx
  exact key g.phq (g.objs, g.out, g.evs) h

theorem preparedPhasing_seats {n : Nat} (g : Game) (h : Seats n g) :
    Seats n (preparedPhasing g) := by
  have prepare (returning : List (Nat × Bool)) (state : Game) (valid : Seats n state) :
      Seats n (phasePrepare returning state) := by
    induction returning generalizing state with
    | nil => exact valid
    | cons entry rest ih =>
      exact ih _ (EffI.run_seats (.prepareCopy entry.1 prepareSpellProfile) state trivial valid)
  have step (request : List Nat × Bool) (state : Game) (valid : Seats n state) :
      Seats n (preparedPhasingStep state request) := by
    let moved := phOne state request
    let phased := { state with objs := moved.objs, out := moved.out, evs := moved.evs, lki := moved.lki }
    have afterMove : Seats n phased := by
      change Seats n moved
      unfold moved phOne
      split <;> intro x hx <;>
        exact map_seats _ _ (keepF _ (fun o => ⟨by simp, by simp⟩)) valid x hx
    change Seats n (if request.2 then expirePrepareCopies phased else phasePrepare state.out phased)
    split
    · exact fun x member => afterMove x (List.mem_filter.mp member).1
    · exact prepare state.out phased afterMove
  have fold (requests : List (List Nat × Bool)) (state : Game) (valid : Seats n state) :
      Seats n (requests.foldl preparedPhasingStep state) := by
    induction requests generalizing state with
    | nil => exact valid
    | cons request rest ih => exact ih _ (step request state valid)
  exact fold g.phq g h

theorem sxoRun_seats {n : Nat} (s : WG) (h : Seats n s.g) : Seats n (sxoRun s).g := by
  refine sxoRun_pres (fun s => Seats n s.g) (fun s h => tfApply_seats _ (preparedPhasing_seats { s.g with sxo := [] } h)) ?_ s h
  intro t q ht
  have hl := leaveStack_seats t q.1 .exile ht
  unfold sxoOne; split
  · split
    · exact hl
    · exact hl
  · exact hl

theorem effF_seats {n : Nat} (tbl dest) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG) (h : Seats n s.g) :
    Seats n (effF tbl dest x s).g := by
  have h1 := sxoRun_seats _ (effCC_seats tbl hT x s h)
  unfold effF; split
  · let post := sxoRun (effCC tbl x s)
    let prepared := resolveSpellMove s.g post x.1 (dest x.1)
    have afterMove : Seats n prepared.g := by
      simpa only [prepared, resolveSpellMove, Seats] using
        leaveStack_seats post x.1 (spellResolutionZone s.g x.1 (dest x.1)) h1
    have completion : (spellExitEffect s.g post.g x.1 (dest x.1)).seatOK n := by
      unfold spellExitEffect
      split
      · simp only [intrinsicPrepareEntry, EffI.seatOK]
        intro eligible
        split <;> simp [prepareNewPermanent, ReplGame.prepareArrivedPermanent, EffI.seatOK]
      · unfold omenResolutionShuffle
        split
        · split <;> simp [EffI.seatOK, CR.ActEv.actEv]
        · trivial
    exact EffI.run_seats _ _ completion afterMove
  · exact h1

theorem effT0_seats {n : Nat} (tbl dest tgt legal) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG) (h : Seats n s.g) :
    Seats n (effT0 tbl dest tgt legal x s).g := by
  unfold effT0; split
  · split
    · exact h
    · split
      · exact counterWG_seats _ _ h
      · exact fun o ho => h o (by rw [eraseU_objs] at ho; exact ho)
  split
  · have safeRef (y : Nat × Nat) : (refTbl s.g tbl y).1.seatOK n := by
      unfold refTbl
      split
      · trivial
      · exact EffI.mask_seatOK _ _ _ (hT y)
    have h1 := effF_seats (maskTbl (refTbl s.g tbl) tgt (legalG legal s.g x.1)) dest
      (fun y => EffI.mask_seatOK _ _ _ (safeRef y)) x
      (if isSpell x then s else curSet x (tgt x) legal s) (by split <;> exact h)
    rcases auraRes_cases (tgt x) (legalG legal s.g x.1) x (effF (maskTbl (refTbl s.g tbl) tgt (legalG legal s.g x.1)) dest x (if isSpell x then s else curSet x (tgt x) legal s)) with e | ⟨a, t, e⟩ <;> rw [e]
    · exact h1
    · exact onObj_seats_attachT _ a t h1
  · split
    · exact leaveStack_seats _ _ _ h
    · exact h

/-! ## player moves -/


theorem effT_seats {n : Nat} (tbl dest tgt legal) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG) (h : Seats n s.g) :
    Seats n (effT tbl dest tgt legal x s).g :=
  effT0_seats tbl dest (tgtE s tgt) legal hT x s h

theorem cast_seats {n : Nat} (cost sorc mp) (c : CS) (pl i : Nat) (seated : pl < n) (h : Seats n c.ps.s.g) :
    Seats n (Gm.cast cost sorc mp c pl i).ps.s.g := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  rename_i o ho
  have hm := (findCast_spec _ _ _ _ ho).1
  split; · exact h
  split; · exact h
  intro x hx
  change x ∈ (toStack c.ps.s.g o (some pl)).objs at hx
  simp only [toStack, stackMove_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h x hx
  · exact ⟨(h o hm).1, seated⟩

theorem sacAll_seats {n : Nat} : ∀ (l : List Nat) (g : Game), Seats n g → Seats n (sacAll g l)
  | [], _, h => h
  | i :: l, g, h => sacAll_seats l _ (sacSelf_seats g i true h)

theorem exGy_seats {n : Nat} (pl : Nat) : ∀ (l : List Nat) (g : Game), Seats n g → Seats n (exGy pl g l)
  | [], _, h => h
  | i :: l, g, h => exGy_seats pl l _ (moveFirst_seats _ _ g h)

/-- item 3 (R32): the generic cost part keeps owners and controllers -/
theorem xPay_seats {n : Nat} (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) (h : Seats n g) : Seats n (xPay a pl src cs g) := by
  obtain ⟨f, e, hf⟩ := xPay_shape a pl src cs g; rw [e]
  intro o' ho; simp only [List.mem_map] at ho; obtain ⟨o, hm, rfl⟩ := ho
  rw [(hf o).2.2.2.1, (hf o).2.2.2.2]; exact h o hm

theorem activate_seats {n : Nat} (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Seats n c.ps.s.g) :
    Seats n (activate abil m c pl src k cs).ps.s.g := by
  refine activate_ind abil m c pl src k cs (fun r => Seats n r.ps.s.g) h ?_ ?_
  · rcases handAct_cases abil m c pl src k with e2 | ⟨a, p', e2⟩ <;> rw [e2]
    · exact h
    · exact selfCost_ind (Seats n) a _ pl src h (fun z => by
          change Seats n (moveActivationSource _ _ _)
          rcases moveActivationSource_cases c.ps.s.g (selfQ a pl src) z with same | moved | ⟨o, present, _, entered⟩
          · rwa [same]
          · rw [moved]; exact moveFirst_seats _ _ _ h
          · rw [entered]; exact toBf_seats _ o o present ⟨rfl, .inl rfl⟩ h) h
  · intro a g0 p' hq
    obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
    have h0 : Seats n { c.ps.s.g with pctr := f } := h
    dsimp only [actTail]; apply xPay_seats; apply crewRec_seats; apply exhMark_seats; apply sacAll_seats; apply sacSelf_seats; apply loyG_seats; split
    · exact tapAll_seats _ _ (setTap_seats _ _ _ h0)
    · split
      · exact tapAll_seats _ _ (setTap_seats _ _ _ h0)
      · exact tapAll_seats _ _ h0

theorem activateMana_seats {n : Nat} (mab paying) (c : CS) (pl src k : Nat) (h : Seats n c.ps.s.g) :
    Seats n (activateMana mab paying c pl src k).ps.s.g := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only; split
  · exact setTap_seats _ _ _ h
  · exact h

/-- the card pool names only seats -/
def RulesOK (n : Nat) (R : Rules) : Prop := (∀ x, (R.eff x).seatOK n) ∧ (∀ k m x a, (R.effMX k m x a).seatOK n) ∧
  (∀ k m x a d, (R.effDv k m x a d).seatOK n) ∧
  (∀ ap np k e, e.seatOK n → (R.effCtx ap np k e).seatOK n) ∧
  (∀ k player g id, (R.sa k).takeOutside player g = some id → player < n) ∧ R.table.n ≤ n

theorem move_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (m : Move) (c : CS) (h : Seats n c.ps.s.g) :
    Seats n (m.apply R c).ps.s.g := by
  cases m with
  | cast pl i =>
    by_cases atTable : pl < R.table.n
    · have castSeats := cast_seats R.cost R.sorc R.main c pl i
        (Nat.lt_of_lt_of_le atTable hR.2.2.2.2.2) h
      exact Move.cast_cases (fun c => Seats n c.ps.s.g) R c pl i h
        (xsCast_cases (fun c => Seats n c.ps.s.g) R pl c _ castSeats
          (fun l q e => exGy_seats pl e _ (retAll_seats q _ (sacAll_seats l _ castSeats))))
    · simp [Move.apply_cast, Nat.le_of_not_gt atTable, h]
  | act pl src k cs => exact activate_seats _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_seats _ _ c pl src k h
  | pass => exact gpass_seats _ _ _ (fun x s hs => effOf_seats R.eff hR.1 x s hs) c.ps h

theorem syncSiegePending_seats {n : Nat} (s : WG) (h : Seats n s.g) :
    Seats n (syncSiegePending s).g :=
  map_seats _ _ (keepF _ (fun o => by
    unfold syncSiegePendingObject
    split <;> exact ⟨rfl, rfl⟩)) h

theorem tmove_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (m : TMove) (c : CS) (h : Seats n c.ps.s.g) :
    Seats n (m.apply R c).ps.s.g := by
  cases m with
  | base m => exact move_seats R hR m c h
  | untap ap =>
    intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold untapGO; split <;> (try split) <;> simp)) h x hx
  | cleanup =>
    intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold clearGO; split <;> simp)) h x hx
  | attack ap as =>
    intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold attackF; dsimp only; split <;> simp)) h x hx
  | damage ds asg => exact runPrims_seats 0 _ _ h
  | check k active => exact window_seats R.abil k active _ (syncSiegePending_seats c.ps.s h)

/-- payment effects never give anything to a new player (seatOK holds for each) -/
theorem payE_seatOK {n pl : Nat} {e : EffI} (h : PayE pl e) : e.seatOK n := by
  induction h with
  | seq _ _ ha hb => exact ⟨ha, hb⟩
  | discard => exact fun _ => ⟨trivial, trivial⟩
  | discardEnter id mods =>
    refine ⟨fun _ => ⟨trivial, trivial⟩, fun entrant entered => ?_⟩
    change (if entered = 1 then ReplGame.entE mods entrant else .prims 0 []).seatOK n
    split
    · unfold ReplGame.entE ReplGame.entX
      repeat' first | constructor | split | trivial
    · trivial
  | unprepare _ => trivial
  | discardReveal _ _ _ valid => exact fun _ => ⟨valid, trivial⟩
  | _ => trivial

theorem tokGone_seats {n : Nat} (g : Game) (h : Seats n g) : Seats n (tokGone g) := fun o ho => h o (tokGone_sub g o ho)

theorem wardPay_seats {n : Nat} (R : Rules) (c : CS) (h : Seats n c.ps.s.g) : Seats n (wardPay R c).ps.s.g := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', _, _, hc, e⟩ <;> rw [e]
  · exact h
  · exact tokGone_seats _ (hc.pres (Seats n) (fun e g he hg => EffI.run_seats e g (payE_seatOK he) hg) h)

theorem tmoveT_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (ctr cpy dest tgt legal) (m : TMove) (c : CS)
    (h : Seats n c.ps.s.g) : Seats n (m.applyT R ctr cpy dest tgt legal c).ps.s.g := by
  unfold TMove.applyT; split
  · exact gpass_seats _ _ _ (fun x s hs => effT_seats _ dest tgt legal (fun y => hR.1 y) x s hs) _ (wardPay_seats R c h)
  · exact tmove_seats R hR _ c h

theorem tplayT_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), Seats n c.ps.s.g → Seats n (tplayT R ctr cpy dest tgt legal ms c).ps.s.g
  | [], _, h => h
  | m :: ms, c, h => tplayT_seats R hR ctr cpy dest tgt legal ms _ (tmoveT_seats R hR ctr cpy dest tgt legal m c h)

/-! ## the combat loop (CMove) with draw replacements -/

/-- 614.11 draw replacements name only seats -/
def RCtxOK (n : Nat) (X : RCtx) : Prop := (∀ g ap e, X.drawR g ap = some e → e.seatOK n) ∧ (∀ g s e, X.skThen g s = some e → e.seatOK n)   -- R10: and the skip-then-act actions

theorem drawG_seats {n : Nat} (ap : Nat) (g : Game) (h : Seats n g) : Seats n (drawG ap g) := by
  unfold drawG; split
  · exact h
  · rename_i r hr
    rw [drawL_eq] at hr
    exact seats_of (g := g) (fun o' ho' => firstTo_desc _ _ _ _ r hr o' ho') h

theorem drawC_seats {n : Nat} (X : RCtx) (hX : RCtxOK n X) (ap : Nat) (g : Game) (h : Seats n g) :
    Seats n (drawC X ap g) := by
  unfold drawC; split
  · rename_i e he; exact EffI.run_seats e g (hX.1 g ap e he) h
  · exact drawG_seats ap g h

theorem cmove_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal)
    (m : CMove) (s : CC) (h : Seats n s.c.ps.s.g) : Seats n (m.apply R ctr cpy dest tgt legal X s).c.ps.s.g := by
  show Seats n (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s.g
  cases m with
  | t m =>
    have := tmoveT_seats R hR ctr cpy dest tgt legal m s.c h
    cases m <;> exact this
  | block dp B => exact h
  | protect _ _ _ => simp only [CMove.apply0]; split <;> exact h
  | band _ _ => exact h
  | attackAt ap as =>
    simp only [CMove.apply0]
    exact tmoveT_seats R hR ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c h
  | draw ap =>
    exact window_seats R.abil _ _ _ (drawC_seats X hX ap _ h)
  | fight dp asg =>
    simp only [CMove.apply0]; split
    · exact batchedLifelink_seats _ _ _ _ (dmgFoldD_seats X _ _ _ _ h)
    · exact h

/-- THEOREM: in the whole combat loop (casting, abilities, priority, resolution with targets,
counters, copies, replacements, turn steps, draws, attacks, blocks, damage, SBAs), every
object's owner and controller stays a seat, as long as the card pool and the draw
replacements only hand objects to seats -/
theorem cplay_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), Seats n s.c.ps.s.g → Seats n (cplay R ctr cpy dest tgt legal X ms s).c.ps.s.g
  | [], _, h => h
  | m :: ms, s, h => cplay_seats R hR X hX ctr cpy dest tgt legal ms _ (cmove_seats R hR X hX ctr cpy dest tgt legal m s h)

end CR.SeatOK

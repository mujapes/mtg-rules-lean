import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
import CR.GameValidStackP1
import CR.GameValidStackP2
import CR.GameValidStackP3
import CR.GameValidStackP4
-- part 5 of CR.GameValidStack (lines 1325-1647 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid

theorem activateMana_v6 (mab paying) (c : CS) (pl src k : Nat) (h : Valid₆ c.ps.s) :
    Valid₆ (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only
  split
  · exact v6_of_back c.ps.s _ (EffI.back (.tap src true) _) (fun x hx _ => hx) h
  · exact h

theorem cast_v6 (cost sorc mp) (c : CS) (pl i : Nat) (h : Valid₆ c.ps.s) : Valid₆ (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  intro x hx hz
  simp only [recordCastColors_objs, toStack, stackMove_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact List.mem_cons_of_mem _ (h x hx hz)
  · exact List.mem_cons_self

/-! ### resolution: while a spell resolves only its own card may lack an entry -/

/-- Valid₆ with an optional exception: the resolving spell `e` -/
def V6x (e : Option Nat) (s : WG) : Prop :=
  ∀ o ∈ s.g.objs, o.zone = .stack → e ≠ some o.p.id → (o.p.id, 0) ∈ s.stack

theorem v6x_back (e) (s s' : WG) (hb : Keeps s'.g s.g)
    (hst : ∀ x ∈ s.stack, isSpell x = true → e ≠ some x.1 → x ∈ s'.stack) (h : V6x e s) : V6x e s' := by
  intro o ho hz he
  obtain ⟨o0, ho0, hid, hz0⟩ := hb o ho hz
  have := hst _ (h o0 ho0 hz0 (by rw [hid]; exact he)) (by simp [isSpell]) (by rw [hid]; exact he)
  rw [hid] at this; exact this

theorem effOf_v6x (e) (tbl : (Nat × Nat) → EffI) (x) (s : WG) (h : V6x e s) : V6x e (effOf tbl x s) :=
  v6x_back e s _ (EffI.back (tbl x) s.g) (fun y hy _ _ => hy) h

theorem leaveRaw_v6x (e) (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (h : V6x e s) : V6x e (leaveRaw s t z) := by
  intro o ho hoz he
  unfold leaveRaw moveStackObj at ho ⊢
  split at ho
  · rename_i hn
    have hne : o.p.id ≠ t := by
      intro ht
      have := List.find?_eq_none.mp hn o ho
      simp [ht, hoz] at this
    simp only [List.mem_filter, isSpell, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨h o ho hoz he, Or.inr (by simpa using hne)⟩
  · simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter, List.mem_singleton, bne_iff_ne, ne_eq] at ho
    rcases ho with ⟨ho, hne⟩ | rfl
    · simp only [List.mem_filter, isSpell, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨h o ho hoz he, Or.inr (by simpa using hne)⟩
    · exact absurd hoz hz0

theorem leave_v6x (e) (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (h : V6x e s) : V6x e (leaveStack s t z) := by
  obtain ⟨x, hx⟩ := leaveStack_eq s t z
  rw [hx]; exact leaveRaw_v6x e (lsS s t z) t _ (lsZ_ne_stack s t z hz0) h

theorem copy_v6x (e) (s : WG) (t : Nat) (c : Option Nat) (h : V6x e s)
    (lastKnown : Bool := false) : V6x e (copyWG s t c lastKnown) := by
  unfold copyWG
  split
  · exact h
  split
  · exact h
  · intro o ho hoz he
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact List.mem_cons_of_mem _ (h o ho hoz he)
    · exact List.mem_cons_self

/-- the resolving spell's card is the only exception; after it leaves, Valid₆ holds again -/
theorem leaveRaw_self_v6 (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (h : V6x (some t) s) :
    Valid₆ (leaveRaw s t z) := by
  intro o ho hoz
  have h' := leaveRaw_v6x (some t) s t z hz0 h o ho hoz
  apply h'
  intro e; cases e
  unfold leaveRaw moveStackObj at ho
  split at ho
  · rename_i hn
    have := List.find?_eq_none.mp hn o ho
    simp [hoz] at this
  · simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨_, hne⟩ | ho
    · simp at hne
    · rw [ho] at hoz; exact absurd hoz hz0

theorem leave_self_v6 (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (h : V6x (some t) s) :
    Valid₆ (leaveStack s t z) := by
  obtain ⟨x, hx⟩ := leaveStack_eq s t z
  rw [hx]; exact leaveRaw_self_v6 (lsS s t z) t _ (lsZ_ne_stack s t z hz0) h

theorem v6_iff (s : WG) : Valid₆ s ↔ V6x none s :=
  ⟨fun h o ho hz _ => h o ho hz, fun h o ho hz => h o ho hz (by simp)⟩

theorem counter_v6x (e) (s : WG) (t : Nat) (h : V6x e s) : V6x e (counterWG s t) := by
  unfold counterWG; split
  · exact h
  · split <;> exact leave_v6x e s t .graveyard (by decide) h

theorem effCC_v6x (e) (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) (h : V6x e s) :
    V6x e (effCC tbl x s) := by
  have h1 : V6x e (effC (fun y => ((tbl y).1, (tbl y).2.1)) x s) := by
    unfold effC; split
    · exact effOf_v6x e _ x s h
    · exact counter_v6x e _ _ (effOf_v6x e _ x s h)
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (V6x e) (fun t c lastKnown _ ht => copy_v6x e t _ (some c) ht lastKnown) h1
  · exact copy_v6x e _ _ _ h1

/-- popping the top entry: only a spell's own card loses its entry -/
theorem pop_v6x (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat)) (hst : s.stack = x :: rest) (h : Valid₆ s) :
    V6x (if isSpell x then some x.1 else none) { s with stack := rest } := by
  intro o ho hz he
  have hm := h o ho hz
  rw [hst] at hm
  rcases List.mem_cons.mp hm with e | hm
  · exfalso; apply he
    have : isSpell x = true := by rw [← e]; rfl
    rw [this, ← e]; simp
  · exact hm

theorem tfApply_v6x (e) (s : WG) (h : V6x e s) : V6x e { s with g := tfApply s.g } := by
  intro o ho hz he
  have ho' : o ∈ s.g.objs.map (tfO s.g) := ho
  obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho'
  rw [(tfO_pure _ o0).2.1] at hz; rw [(tfO_pure _ o0).1] at he ⊢; exact h o0 ho0 hz he

/-- W3c: phasing requests change no stack object (only battlefield/phased zones) -/
theorem phOne_v6x (e) (s : WG) (r : List Nat × Bool) (h : V6x e s) : V6x e { s with g := phOne s.g r } := by
  have key : ∀ (L : List Nat) (z : Zone) (g' : Game), g'.objs = s.g.objs.map (phz L z) →
      (z = .battlefield ∨ z = .phased) → V6x e { s with g := g' } := by
    intro L z g' hg hz o ho hs he
    rw [hg] at ho; obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho
    by_cases hb : o0.zone = .battlefield ∨ o0.zone = .phased
    · rcases phz_bf L o0 z hz hb with e1 | e1 <;> rw [e1] at hs <;> cases hs
    · have hb1 : o0.zone ≠ .battlefield := fun h => hb (.inl h)
      have hb2 : o0.zone ≠ .phased := fun h => hb (.inr h)
      rw [phz_other L z o0 hb1 hb2] at hs
      have := h o0 ho0 hs (by simpa using he); simpa using this
  unfold phOne; split
  · exact key _ .phased _ rfl (.inr rfl)
  · exact key _ .battlefield _ rfl (.inl rfl)

theorem phApply_v6x (e) (s : WG) (h : V6x e s) : V6x e { s with g := phApply s.g } := by
  have tr : ∀ g1 g2 : Game, V6x e { s with g := g1 } → g2.objs = g1.objs → V6x e { s with g := g2 } := by
    intro g1 g2 h1 ho o hm; rw [ho] at hm; exact h1 o hm
  have key : ∀ (l : List (List Nat × Bool)) (acc : List GO × List (Nat × Bool) × List Event),
      V6x e { s with g := { s.g with objs := acc.1, out := acc.2.1, evs := acc.2.2 } } →
      V6x e { s with g := { s.g with objs := (l.foldl (phStepF s.g) acc).1, out := (l.foldl (phStepF s.g) acc).2.1,
                                     evs := (l.foldl (phStepF s.g) acc).2.2 } } := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons r rs ih =>
      intro acc ha; refine ih _ ?_
      exact tr _ _ (phOne_v6x e { s with g := { s.g with objs := acc.1, out := acc.2.1, evs := acc.2.2 } } r ha) rfl
  exact tr _ _ (key s.g.phq (s.g.objs, s.g.out, s.g.evs) h) rfl

theorem phasePrepare_v6x (except : Option Nat) (returning : List (Nat × Bool))
    (s : WG) (h : V6x except s) : V6x except { s with g := phasePrepare returning s.g } := by
  induction returning generalizing s with
  | nil => exact h
  | cons entry rest ih =>
    let effect := EffI.prepareCopy entry.1 prepareSpellProfile
    let copied := { s with g := effect.run s.g }
    have valid : V6x except copied :=
      v6x_back except s copied (EffI.back effect s.g) (fun _ present _ _ => present) h
    exact ih copied valid

theorem preparedPhasing_v6x (except : Option Nat) (s : WG) (h : V6x except s) :
    V6x except { s with g := preparedPhasing s.g } := by
  have step (request : List Nat × Bool) (g : Game) (valid : V6x except { s with g }) :
      V6x except { s with g := preparedPhasingStep g request } := by
    let moved := phOne g request
    let state := { g with objs := moved.objs, out := moved.out, evs := moved.evs, lki := moved.lki }
    have afterMove : V6x except { s with g := state } := phOne_v6x except { s with g } request valid
    change V6x except { s with g := if request.2 then expirePrepareCopies state else phasePrepare g.out state }
    split
    · exact fun o member => afterMove o (List.mem_filter.mp member).1
    · exact phasePrepare_v6x except g.out { s with g := state } afterMove
  have fold (requests : List (List Nat × Bool)) (g : Game) (valid : V6x except { s with g }) :
      V6x except { s with g := requests.foldl preparedPhasingStep g } := by
    induction requests generalizing g with
    | nil => exact valid
    | cons request rest ih => exact ih _ (step request g valid)
  exact fold s.g.phq s.g h

theorem sxoRun_v6x (e) (s : WG) (h : V6x e s) : V6x e (sxoRun s) := by
  refine sxoRun_pres (V6x e) (fun s h => tfApply_v6x e _ (preparedPhasing_v6x e { s with g := { s.g with sxo := [] } } h)) ?_ s h
  intro t q ht
  have hl := leave_v6x e t q.1 .exile (by decide) ht
  unfold sxoOne; split
  · split
    · exact hl
    · exact hl
  · exact hl

theorem effF_v6 (tbl dest) (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat)) (hst : s.stack = x :: rest)
    (h : Valid₆ s) : Valid₆ (effF tbl dest x { s with stack := rest }) := by
  have hp := pop_v6x s x rest hst h
  unfold effF; split
  · rename_i hs
    rw [if_pos hs] at hp
    let start := { s with stack := rest }
    let post := sxoRun (effCC tbl x start)
    let prepared := resolveSpellMove s.g post x.1 (dest x.1)
    have afterMove : Valid₆ prepared := by
      simpa only [prepared, resolveSpellMove, Valid₆] using
        leave_self_v6 post x.1 (spellResolutionZone s.g x.1 (dest x.1))
          (spellResolutionZone_ne_stack _ _ _) (sxoRun_v6x _ _ (effCC_v6x _ tbl x _ hp))
    exact (v6_iff _).2 (effOf_v6x none
      (fun _ => omenResolutionShuffle s.g post.g x.1 (dest x.1))
      (x.1, 0) prepared ((v6_iff _).1 afterMove))
  · rename_i hs; rw [if_neg hs] at hp
    exact (v6_iff _).2 (sxoRun_v6x _ _ (effCC_v6x _ tbl x _ hp))

theorem gpassF_v6 (t abil) (tbl dest) (c : CS) (h : Valid₆ c.ps.s) :
    Valid₆ (gpassPrepared t abil (effF tbl dest) c.ps).s := by
  unfold gpassPrepared; split
  · exact h
  · split
    · exact h
    · show Valid₆ (resolveTopPrepared abil (effF tbl dest) t.n c.ps.active c.ps.s)
      unfold resolveTopPrepared; split
      · exact h
      · rename_i x rest hst
        exact window_v6 abil _ _ _ (effF_v6 tbl dest c.ps.s x rest hst h)

theorem move_v6 (R : Rules) (m : Move) (c : CS) (hm : m ≠ .pass) (h : Valid₆ c.ps.s) : Valid₆ (m.apply R c).ps.s := by
  cases m with
  | cast pl i => exact Move.cast_cases (fun c => Valid₆ c.ps.s) R c pl i h (xsCast_cases (fun c => Valid₆ c.ps.s) R pl c _ (cast_v6 _ _ _ c pl i h) (fun l q e => v6_of_back _ _ (keeps_trans _ _ _ (exGy_back pl e _) (keeps_trans _ _ _ (retAll_back q _) (sacAll_back l _))) (fun x hx _ => hx) (cast_v6 _ _ _ c pl i h)))
  | act pl src k cs => exact activate_v6 _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_v6 _ _ c pl src k h
  | pass => exact absurd rfl hm

theorem tmoveF_v6 (R : Rules) (ctr cpy dest) (m : TMove) (c : CS) (h : Valid₆ c.ps.s) :
    Valid₆ (m.applyF R ctr cpy dest c).ps.s := by
  unfold TMove.applyF; split
  · exact gpassF_v6 _ _ _ _ c h
  · rename_i hne
    cases m with
    | base m => exact move_v6 R m c (fun e => hne (by rw [e])) h
    | untap ap => exact editG_v6 _ (untap_pure ap) c h
    | cleanup => exact editG_v6 _ cleanup_pure c h
    | attack ap as => exact editG_v6 _ (tapIds_pure _ _) c h
    | damage ds asg => exact damage_v6 ds asg c h
    | check n active =>
      have prepared : Valid₆ (syncSiegePending c.ps.s) := by
        simpa only [syncSiegePending, Valid₆, editG, setGame] using
          editG_v6 _ (syncSiegePendingObject_pure c.ps.s) c h
      exact window_v6 R.abil n active (syncSiegePending c.ps.s) prepared

/-- THEOREM: no input sequence ever leaves a card on the stack without its spell entry
(and all earlier invariants hold too) -/
theorem tplayF_v6 (R : Rules) (ctr cpy dest) :
    ∀ (ms : List TMove) (c : CS), Inv c → Valid₆ c.ps.s →
      Inv (tplayF R ctr cpy dest ms c) ∧ Valid₆ (tplayF R ctr cpy dest ms c).ps.s
  | [], c, h, h6 => ⟨h, h6⟩
  | m :: ms, c, h, h6 => by
    show Inv (tplayF R ctr cpy dest ms (m.applyF R ctr cpy dest c)) ∧ Valid₆ (tplayF R ctr cpy dest ms (m.applyF R ctr cpy dest c)).ps.s
    apply tplayF_v6 R ctr cpy dest ms
    · have := tplayF_inv R ctr cpy dest [m] c h; exact this
    · exact tmoveF_v6 R ctr cpy dest m c h6

/-! ## 608.2b targets: a spell whose target became illegal does nothing and goes to the graveyard -/

/-! ## 303.4a/608.3: a resolving Aura spell enters attached to its first legal target -/

private def permanentOfSpell (spell : Nat) : Event → Option Nat
  | .zone source permanent .stack .battlefield =>
    if source = spell then some permanent else none
  | _ => none

/-- Look up the permanent by the spell's zone event. Later timestamps do not
change which object the spell became. -/
def resolvedPermanent (g : Game) (spell : Nat) : Option GO :=
  (g.evs.reverse.findSome? (permanentOfSpell spell)).bind (findBf g)

theorem resolvedPermanent_onBf (g : Game) (spell : Nat) (o : GO)
    (found : resolvedPermanent g spell = some o) : findBf g o.p.id = some o := by
  obtain ⟨id, _, atID⟩ := Option.bind_eq_some_iff.mp found
  have matching := List.find?_some atID
  simp only [Bool.and_eq_true, beq_iff_eq] at matching
  rwa [matching.1]

theorem resolvedPermanent_after_entry (g : Game) (t : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == t && x.zone == .stack) = some o) :
    resolvedPermanent (moveStackObj g t .battlefield) t =
      findBf (moveStackObj g t .battlefield) g.fresh := by
  have entry (p : SB.Perm) :
      (stackMoveEvents t g.fresh .battlefield o p).reverse.findSome? (permanentOfSpell t) = some g.fresh := by
    unfold stackMoveEvents
    split
    · cases left : p.des.contains roomLeftUnlocked <;> cases right : p.des.contains roomRightUnlocked <;>
        simp [left, right, permanentOfSpell, List.findSome?]
    · simp [permanentOfSpell]
  simp [resolvedPermanent, moveStackObj, found, List.reverse_append, List.findSome?_append, entry]

/-- Attach the resolved Aura to its first still-legal target. -/
def auraRes (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG) : WG :=
  if isSpell x then
    match ts.find? ok, resolvedPermanent s.g x.1 with
    | some x, some o => if o.p.aura then { s with g := attachT s.g o.p.id x } else s
    | _, _ => s
  else s

theorem auraRes_cases (ts ok x) (s : WG) :
    auraRes ts ok x s = s ∨ ∃ a h, auraRes ts ok x s = { s with g := attachT s.g a h } := by
  unfold auraRes; split
  · split
    · split
      · exact Or.inr ⟨_, _, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem attachG_map (g : Game) (a t : Nat) :
    (attachG g a t).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  exact onObj_ids g a _ (attachF_id g t)

theorem attachG_zt (g : Game) (a t : Nat) : (attachG g a t).objs.map zt = g.objs.map zt := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  exact onObj_zt _ _ _ (fun _ => rfl)

theorem attachG_fresh_le (g : Game) (a t : Nat) : g.fresh ≤ (attachG g a t).fresh := by
  rcases attachG_cases g a t with e | e
  · rw [e]; exact Nat.le_refl _
  · rw [e]; exact Nat.le_trans (Nat.le_succ _) (attachStamped_fresh _ _ _)

theorem attachT_map (g : Game) (a : Nat) (t : Tgt) :
    (attachT g a t).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  rcases attachT_cases g a t with e | ⟨f, hf, e⟩ <;> rw [e]
  exact onObj_ids g a f (fun x => ⟨(hf x).1, (hf x).2.1⟩)

theorem attachT_zt (g : Game) (a : Nat) (t : Tgt) : (attachT g a t).objs.map zt = g.objs.map zt := by
  rcases attachT_cases g a t with e | ⟨f, hf, e⟩ <;> rw [e]
  exact onObj_zt _ _ _ (fun x => by simp [zt, (hf x).2.1, (hf x).2.2.1])

theorem attachT_fresh_le (g : Game) (a : Nat) (t : Tgt) : g.fresh ≤ (attachT g a t).fresh := by
  rcases attachT_cases g a t with e | ⟨f, _, e⟩
  · rw [e]; exact Nat.le_refl _
  · rw [e]; exact Nat.le_trans (Nat.le_succ _) (attachStamped_fresh _ _ _)

theorem attachWG_T2 (s : WG) (a : Nat) (t : Tgt) (h : T2 s) : T2 { s with g := attachT s.g a t } := by
  refine ⟨transfer_fresh_le _ _ (attachT_map _ a t) (attachT_fresh_le _ a t) h.1, ?_, valid5_of_zt _ _ (attachT_zt _ a t) h.2.2.1, h.2.2.2⟩
  intro y hy hs
  obtain ⟨o, ho, hi, hz⟩ := h.2.1 y hy hs
  obtain ⟨o', ho', hi', hz'⟩ := keeps_of_map _ _ (attachT_map s.g a t) o ho hz
  exact ⟨o', ho', hi'.trans hi, hz'⟩

theorem attachWG_v6 (s : WG) (a : Nat) (t : Tgt) (h : Valid₆ s) : Valid₆ { s with g := attachT s.g a t } :=
  v6_of_back s _ (keeps_of_map _ _ (attachT_map s.g a t).symm) (fun x hx _ => hx) h

theorem auraRes_T2 (ts ok x) (s : WG) (h : T2 s) : T2 (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]
  · exact h
  · exact attachWG_T2 s a t h

theorem auraRes_v6 (ts ok x) (s : WG) (h : Valid₆ s) : Valid₆ (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]
  · exact h
  · exact attachWG_v6 s a t h

theorem auraRes_pt (ts ok x) (s : WG) : (auraRes ts ok x s).pt = s.pt := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]

/-! ## 113.7a/601.2c/603.3d: each ability entry on the stack keeps its own targets

`WG.etg` holds one record (entry id, stack key, targets) per ability entry, newest first; the r-th
newest record of a key belongs to the r-th topmost copy of that key on the stack. -/

/-- remove the r-th occurrence (0 = topmost) of y -/
def eraseOcc (y : Nat × Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | r, a :: l => if a = y then (if r = 0 then l else a :: eraseOcc y (r - 1) l) else a :: eraseOcc y r l

theorem mem_of_mem_eraseOcc (y : Nat × Nat) : ∀ (r : Nat) (l : List (Nat × Nat)) (z : Nat × Nat),
    z ∈ eraseOcc y r l → z ∈ l
  | _, [], _, h => by simp [eraseOcc] at h
  | r, a :: l, z, h => by
    unfold eraseOcc at h; split at h
    · split at h
      · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp h with e | e
        · exact e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_eraseOcc y _ l z e)
    · rcases List.mem_cons.mp h with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_eraseOcc y _ l z e)

theorem mem_eraseOcc_of_ne (y : Nat × Nat) : ∀ (r : Nat) (l : List (Nat × Nat)) (z : Nat × Nat),
    z ≠ y → z ∈ l → z ∈ eraseOcc y r l
  | _, [], _, _, h => by simp at h
  | r, a :: l, z, hn, h => by
    unfold eraseOcc; rcases List.mem_cons.mp h with e | e
    · subst e; simp [hn]
    · split
      · split
        · exact e
        · exact List.mem_cons_of_mem _ (mem_eraseOcc_of_ne y _ l z hn e)
      · exact List.mem_cons_of_mem _ (mem_eraseOcc_of_ne y _ l z hn e)

/-- the record of the topmost copy of key y: (entry id, targets) -/
def recOf (s : WG) (y : Nat × Nat) : Option (Nat × List Tgt) :=
  (s.etg.find? (·.2.1 == y)).map fun r => (r.1, r.2.2)

/-- 608.2b: the targets the entry y was put with: a spell's come from `tgt` (its cast choice), an
ability entry's from its own record -/
def tgtE (s : WG) (tgt : (Nat × Nat) → List Tgt) (y : Nat × Nat) : List Tgt :=
  if isSpell y then tgt y else match recOf s y with
    | some r => r.2
    | none => tgt y

/-- keep, per key, only as many records as copies on the stack (the oldest ones: a copy that left
from the top took the newest record) -/
def syncE (st : List (Nat × Nat)) : List (Nat × (Nat × Nat) × List Tgt) → List (Nat × (Nat × Nat) × List Tgt)
  | [] => []
  | r :: l => if ((syncE st l).filter (·.2.1 == r.2.1)).length < st.count r.2.1 then r :: syncE st l else syncE st l

def syncWG (s : WG) : WG :=
  let entries := syncE s.stack s.etg
  { s with etg := entries, eAbilityCopies := s.eAbilityCopies.filter (fun id => entries.any (·.1 == id)) }

/-- 701.6a: counter the ability entry with id u (its own copy, its record goes too); R26 (GAPS 318,
603.10e): a `countered` event naming the ability's source is emitted, as counterWG does for a spell -/
def eraseU (s : WG) (u : Nat) : WG :=
  match s.etg.find? (·.1 == u) with
  | some r => if isSpell r.2.1 then s else
      { s with stack := eraseOcc r.2.1 ((s.etg.takeWhile (·.1 != u)).filter (·.2.1 == r.2.1)).length s.stack,
               etg := s.etg.filter (·.1 != u),
               g := { s.g with evs := s.g.evs ++ [.countered r.2.1.1] } }
  | none => s

theorem eraseU_mem (s : WG) (u : Nat) (z : Nat × Nat) (h : z ∈ (eraseU s u).stack) : z ∈ s.stack := by
  unfold eraseU at h; split at h
  · split at h
    · exact h
    · exact mem_of_mem_eraseOcc _ _ _ z h
  · exact h

theorem eraseU_keeps (s : WG) (u : Nat) (z : Nat × Nat) (hz : isSpell z = true) (h : z ∈ s.stack) :
    z ∈ (eraseU s u).stack := by
  unfold eraseU; split
  · split
    · exact h
    · rename_i hs; exact mem_eraseOcc_of_ne _ _ _ z (by intro e; subst e; simp_all) h
  · exact h

theorem eraseU_eq (s : WG) (u : Nat) : ∃ st e ev, eraseU s u = { s with stack := st, etg := e, g := { s.g with evs := ev } } := by
  unfold eraseU; split
  · split
    · exact ⟨s.stack, s.etg, s.g.evs, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  · exact ⟨s.stack, s.etg, s.g.evs, rfl⟩

/-- countering an ability changes no object (only the stack, the records and the event log) -/
theorem eraseU_objs (s : WG) (u : Nat) : (eraseU s u).g.objs = s.g.objs := by
  unfold eraseU; split
  · split <;> rfl
  · rfl

/-- 603.10e (R26, GAPS 318): countering a (non-spell) stack entry emits `countered` for its source -/
theorem eraseU_event (s : WG) (u : Nat) (r) (hr : s.etg.find? (·.1 == u) = some r) (hs : isSpell r.2.1 = false) :
    (eraseU s u).g.evs = s.g.evs ++ [.countered r.2.1.1] := by
  unfold eraseU; rw [hr]; simp [hs]

/-- the event log only grows -/
theorem eraseU_evs (s : WG) (u : Nat) : ∃ l, (eraseU s u).g.evs = s.g.evs ++ l := by
  unfold eraseU; split
  · split
    · exact ⟨[], by simp⟩
    · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

end CR.GameValidStack

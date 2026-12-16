import CR.ProtPlayer
import CR.GameLeaveAll
/-!
# GAPS 137: the general target rule is part of the loop (115.4, 601.2c, 608.2b, 702.11, 702.16b, 702.18)

The loop's `legal` parameter is only the card-specific part of a target rule ("target creature").
The loop itself always intersects it with `GameValidStack.tgtGen` via `legalG`:
* 601.2c: `choiceOK` (the castC input) checks every chosen target with `legalG` against the state
  at the moment of choice, source = the card being cast
* 608.2b: `effT` (the loop's only resolution function, used by `.base .pass`) rechecks every target
  with `legalG`, source = the stack entry's object (last known information if it left)
`tgtGen`: protection from the source (702.16b, objects and players), shroud (702.18a), hexproof
(from a quality) against an opponent of the source's controller (702.11b/d), all live (kwP6, colNow).
-/
namespace CR.TargetRule
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- The default object target must be a visible battlefield permanent.
Card text that names another zone supplies a different target predicate. -/
def targetPermanent (g : Game) (id : Nat) : Option GO :=
  (findBf g id).filter (fun _ => !(g.out.any (·.1 == id)))

def permanentTarget (g : Game) : Tgt → Bool
  | .obj id => (targetPermanent g id).isSome
  | .pl _ => false

/-- "Any target" means a player, creature, planeswalker, or battle. -/
def anyTarget (g : Game) : Tgt → Bool
  | .pl seat => liveP g seat
  | .obj id => (targetPermanent g id).any fun o =>
      o.p.isCreature || o.p.pw || o.p.hasType SB.CT.battle

theorem permanentTarget_on_battlefield (g : Game) (source id : Nat)
    (h : legalG permanentTarget g source (.obj id) = true) :
    ∃ o, findBf g id = some o ∧ (g.out.any (·.1 == id)) = false := by
  have ht : permanentTarget g (.obj id) = true := (Bool.and_eq_true_iff.mp h).1
  cases ho : findBf g id with
  | none => simp [permanentTarget, targetPermanent, ho] at ht
  | some o => exact ⟨o, rfl, by simpa [permanentTarget, targetPermanent, ho] using ht⟩

theorem anyTarget_object (g : Game) (id : Nat) (o : GO)
    (h : findBf g id = some o) (hp : (g.out.any (·.1 == id)) = false) :
    anyTarget g (.obj id) = true ↔
      o.p.isCreature = true ∨ o.p.pw = true ∨ o.p.hasType SB.CT.battle = true := by
  simp [anyTarget, targetPermanent, h, hp, or_assoc]

/-! ## the general part -/

theorem gen_prot (g : Game) (s : SB.Perm) (t : Nat) (o : GO) (ho : objById g t = some o)
    (hp : protFrom g o s = true) : tgtGen g s (.obj t) = false := by simp [tgtGen, ho, hp]

theorem gen_shroud (g : Game) (s : SB.Perm) (t : Nat) (o : GO) (ho : objById g t = some o)
    (hp : hasShroud g o = true) : tgtGen g s (.obj t) = false := by simp [tgtGen, ho, hp]

theorem gen_hex (g : Game) (s : SB.Perm) (t : Nat) (o : GO) (ho : objById g t = some o)
    (hc : o.p.ctrl ≠ s.ctrl) (hp : hexFrom g o s = true) : tgtGen g s (.obj t) = false := by
  simp [tgtGen, ho, hp, hc]

theorem gen_pl (g : Game) (s : SB.Perm) (p : Nat) (hp : protPl g p s = true) :
    tgtGen g s (.pl p) = false := by simp [tgtGen, hp]

/-- 702.18 for players: a player with shroud can't be targeted -/
theorem gen_pl_shroud (g : Game) (s : SB.Perm) (p : Nat) (hp : shroudPl g p = true) :
    tgtGen g s (.pl p) = false := by simp [tgtGen, hp]

/-- 702.11 for players: a player with hexproof (from a quality s has) can't be targeted by an
opponent's spell or ability -/
theorem gen_pl_hex (g : Game) (s : SB.Perm) (p : Nat) (hc : p ≠ s.ctrl) (hp : hexPl g p s = true) :
    tgtGen g s (.pl p) = false := by simp [tgtGen, hp, hc]

/-- 702.11b: a player's own spells and abilities can target them through hexproof -/
theorem gen_pl_hex_own (g : Game) (s : SB.Perm) (p : Nat) (hc : p = s.ctrl)
    (hp : protPl g p s = false) (hs : shroudPl g p = false) : tgtGen g s (.pl p) = true := by
  subst hc; simp [tgtGen, hp, hs]

/-- 702.11b: hexproof never stops its own controller's spells and abilities -/
theorem gen_hex_own (g : Game) (s : SB.Perm) (t : Nat) (o : GO) (ho : objById g t = some o)
    (hc : o.p.ctrl = s.ctrl) (hp : protFrom g o s = false) (hs : hasShroud g o = false) :
    tgtGen g s (.obj t) = true := by simp [tgtGen, ho, hp, hs, hc]

/-- what a target accepted by `legalG` satisfies: the card part and, for a known source, the
general part -/
theorem legalG_spec (legal) (g : Game) (src : Nat) (t : Tgt) (s : GO) (hs : objById g src = some s)
    (h : legalG legal g src t = true) : legal g t = true ∧ tgtGen g s.p t = true := by
  simp only [legalG, hs, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1⟩

/-- THEOREM (702.16b/702.18a/702.11b): the general part, unfolded -/
theorem legalG_no_bad (legal) (g : Game) (src : Nat) (s : GO) (hs : objById g src = some s)
    (t : Tgt) (h : legalG legal g src t = true) :
    (∀ tid o, t = .obj tid → objById g tid = some o →
      protFrom g o s.p = false ∧ hasShroud g o = false ∧ (o.p.ctrl ≠ s.p.ctrl → hexFrom g o s.p = false)) ∧
    (∀ p, t = .pl p → protPl g p s.p = false ∧ shroudPl g p = false ∧ (p ≠ s.p.ctrl → hexPl g p s.p = false)) := by
  have hg := (legalG_spec legal g src t s hs h).2
  refine ⟨fun tid o e ho => ?_, fun p e => ?_⟩
  · subst e; simp [tgtGen, ho] at hg
    exact ⟨hg.1.1, hg.1.2, fun hc => hg.2.resolve_left hc⟩
  · subst e; simp [tgtGen] at hg
    exact ⟨hg.1.1, hg.1.2, fun hc => hg.2.resolve_left hc⟩

/-! ## 601.2c: every choice of targets the loop accepts -/

/-- every spell-choice entry that appears in a step was made, in the state before the step, by a
source that exists there, with every target passing `legalG` -/
def NewOK (legal : Game → Tgt → Bool) (s s1 : FC) : Prop :=
  ∀ e ∈ s1.chs, e ∉ s.chs → ∃ src o, objById s.cc.c.ps.s.g src = some o ∧
    ∀ t ∈ e.2.2.2, legalG legal s.cc.c.ps.s.g src t = true

theorem newOK_same (legal) (s s1 : FC) (h : s1.chs = s.chs) : NewOK legal s s1 := by
  intro e he hn; rw [h] at he; exact absurd he hn

theorem newOK_nil (legal) (s s1 : FC) (h : s1.chs = []) : NewOK legal s s1 := by
  intro e he; rw [h] at he; cases he

theorem findHand_obj (g : Game) (pl i : Nat) (o : GO) (h : findHand g pl i = some o) :
    ∃ o', objById g o.p.id = some o' := by
  have hm := List.mem_of_find?_eq_some h
  have : (g.objs.find? fun x => x.p.id == o.p.id).isSome := by
    rw [List.find?_isSome]; exact ⟨o, hm, by simp⟩
  exact Option.isSome_iff_exists.mp this

theorem findCast_obj (g : Game) (pl i : Nat) (o : GO) (h : findCast g pl i = some o) :
    ∃ o', objById g o.p.id = some o' := by
  have hm := (findCast_spec _ _ _ _ h).1
  have : (g.objs.find? fun x => x.p.id == o.p.id).isSome := by
    rw [List.find?_isSome]; exact ⟨o, hm, by simp⟩
  exact Option.isSome_iff_exists.mp this

/-- THEOREM (601.2c): one flow step never records a target the general rule forbids -/
theorem fcstep_newOK (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    NewOK legal s (fcstep R ctr cpy dest tgt legal X a s i) := by
  unfold fcstep
  by_cases hd : s.cc.c.ps.stepDone = true
  · rw [if_pos hd]
    split
    · apply newOK_same
      cases i <;> try rfl
      simp only [discStep]
      split <;> rfl
    · exact newOK_nil legal _ _ rfl
  · rw [if_neg hd]
    cases i with
    | castC i md x tg alt adds dv fd =>
      simp only
      split
      · exact newOK_same legal _ _ rfl
      · rename_i o hf
        split
        · rename_i hc
          split
          · split
            · exact newOK_same legal _ _ rfl
            · intro e he hn
              rcases List.mem_cons.mp he with e1 | e1
              · subst e1
                obtain ⟨o', ho'⟩ := findCast_obj _ _ _ o hf
                refine ⟨o.p.id, o', (by unfold objById at ho' ⊢; rwa [(gyP_objs R _ _ _).1] at ho'), ?_⟩
                simp only [Bool.and_eq_true] at hc
                have := hc.1.1.1.1.1.1.1.1.2
                simp only [choiceOK, Bool.and_eq_true, List.all_eq_true] at this
                exact this.1.1.2
              · exact absurd e1 hn
          · exact newOK_same legal _ _ rfl
        · exact newOK_same legal _ _ rfl
    | m mv tg =>
      simp only; split
      · exact newOK_same legal _ _ rfl
      · apply newOK_same; show (preAct s _ mv).chs = s.chs; unfold preAct; split <;> rfl
    | land j => simp only; split <;> exact newOK_same legal _ _ rfl
    | exileSA _ _ _ =>
      simp only; split
      · split <;> exact newOK_same legal _ _ rfl
      · exact newOK_same legal _ _ rfl
    | _ => first | exact newOK_same legal _ _ rfl | (simp only; split <;> exact newOK_same legal _ _ rfl)

/-- R96 (bundle B1): a cast is looked at with the card's chosen set of characteristics in use
(FaceStep.faceIn): the state the loop's target rule reads is s itself or s with that choice applied
(same recorded choices) -/
def Seen (s s0 : FC) : Prop := s0.chs = s.chs ∧ (s0 = s ∨ ∃ j k transformed, s0 = faceIn s j k transformed)

theorem fcstepF_newOK (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    ∃ s0, Seen s s0 ∧ NewOK legal s0 (fcstepF R ctr cpy dest tgt legal X a s i) := by
  have h0 : ∃ s0, Seen s s0 ∧ NewOK legal s0 (fcstep R ctr cpy dest tgt legal X a s i) :=
    ⟨s, ⟨rfl, Or.inl rfl⟩, fcstep_newOK R ctr cpy dest tgt legal X a s i⟩
  have hs : ∃ s0, Seen s s0 ∧ NewOK legal s0 s := ⟨s, ⟨rfl, Or.inl rfl⟩, newOK_same legal _ _ rfl⟩
  have key : ∀ (land : Bool) (j : Nat) (faceDown : Bool) (disturb : GO → Bool), ∃ s0, Seen s s0 ∧
      NewOK legal s0 (faceStep (fun s' => fcstep R ctr cpy dest tgt legal X a s' i) land s j faceDown disturb) := by
    intro land j faceDown disturb
    unfold faceStep; split
    · exact h0
    · rename_i o found
      split
      · exact h0
      · dsimp only; split
        · let transformed := forceTransformed land s o || disturb o
          let index := if transformed then 1 else announcedFace s j o faceDown
          let selected := faceIn s j index transformed
          change ∃ s0, Seen s s0 ∧ NewOK legal s0
            (faceBack s (fcstep R ctr cpy dest tgt legal X a selected i))
          by_cases returned : (fcstep R ctr cpy dest tgt legal X a selected i).cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh
          · simpa [faceBack, returned] using hs
          · rw [faceBack, if_neg returned]
            exact ⟨selected, ⟨rfl, Or.inr ⟨j, index, transformed, rfl⟩⟩,
              fcstep_newOK R ctr cpy dest tgt legal X a selected i⟩
        · exact hs
  cases i with
  | castC j md x tg alt adds dv fd =>
    unfold fcstepF; dsimp only; split
    · exact h0
    · exact key false j fd (disturbTransformed R s alt)
  | land j =>
    unfold fcstepF; dsimp only; split
    · exact h0
    · exact key true j false (fun _ => false)
  | _ => exact h0

theorem gstep_newOK (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    ∃ s0, Seen s s0 ∧ NewOK legal s0 (gstep R ctr cpy dest tgt legal X a s i) := by
  unfold gstep; split
  · exact ⟨s, ⟨rfl, Or.inl rfl⟩, newOK_same legal _ _ rfl⟩
  · split
    · exact ⟨s, ⟨rfl, Or.inl rfl⟩, fcstep_newOK R ctr cpy dest tgt legal X a s _⟩
    · exact fcstepF_newOK R ctr cpy dest tgt legal X a s i

/-- THEOREM (601.2c, whole input): an input of the full game (flow step, 800.4a purge, 603.3d
announcements) records only targets that were legal by the loop's rule when they were chosen
(R96: in the state the cast was looked at, `Seen`: the card's chosen set of characteristics in use) -/
theorem lstep_newOK (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    ∃ s0, Seen s s0 ∧ NewOK legal s0 (lstep R ctr cpy dest tgt legal X a s i) := by
  unfold lstep; split
  · exact ⟨s, ⟨rfl, Or.inl rfl⟩, newOK_same legal _ _ rfl⟩
  · split
    · refine ⟨s, ⟨rfl, Or.inl rfl⟩, ?_⟩; apply newOK_same; unfold annFC; split <;> rfl
    obtain ⟨s0, hs0, h⟩ := gstep_newOK R ctr cpy dest tgt legal X a s i
    have e1 : (annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)))).chs =
        (gstep R ctr cpy dest tgt legal X a s i).chs := by
      unfold annFC; split <;> rfl
    refine ⟨s0, hs0, ?_⟩
    intro e he hn
    have he' : e ∈ (annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)))).chs := he
    rw [e1] at he'; exact h e he' hn

/-! ## abilities: 602.2b (activation) and 603.3d (triggers) -/

/-- THEOREM (602.2b -> 601.2c): an activation input whose chosen targets (tg, else the default
choice) fail the loop's target rule (card part or protection/shroud/hexproof, source = the
ability's object) changes nothing -/
theorem act_bad_refused (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (tg : Option (List Tgt)) (hd : s.cc.c.ps.stepDone = false) (t : Tgt)
    (ht : t ∈ actTg (tgtC s tgt) tg (src, 2 * k + 1))
    (hb : legalG legal s.cc.c.ps.s.g src t = false) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s := by
  have : actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g (.act pl src k cs) = true := by
    simp only [actTgtBad, Bool.not_eq_true', List.all_eq_false]
    exact ⟨t, ht, by simp [hb]⟩
  simp [fcstep, hd, this]

/-- THEOREM (whole games, activations): in ANY run, an activation input with a target the loop's
rule forbids is a no-op of the flow step (gstep) -/
theorem lrun_act_ok (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (tg : Option (List Tgt)) (hd : s.cc.c.ps.stepDone = false) (ho : out s = false)
    (hbad : ∃ t ∈ actTg (tgtC s tgt) tg (src, 2 * k + 1), legalG legal s.cc.c.ps.s.g src t = false) :
    gstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s := by
  obtain ⟨t, ht, hb⟩ := hbad
  unfold gstep; split
  · rfl
  · rw [if_neg (by simp [ho])]; exact act_bad_refused R ctr cpy dest tgt legal X a s pl src k cs tg hd t ht hb

/-! ## 113.7a: every ability entry keeps its own targets -/

theorem syncE_sub (st : List (Nat × Nat)) : ∀ (l : List (Nat × (Nat × Nat) × List Tgt)) r, r ∈ syncE st l → r ∈ l
  | [], _, h => by simp [syncE] at h
  | x :: l, r, h => by
    unfold syncE at h; split at h
    · rcases List.mem_cons.mp h with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (syncE_sub st l r e)
    · exact List.mem_cons_of_mem _ (syncE_sub st l r h)

/-- THEOREM (602.2b/601.2c): an activation input puts a record for its entry: a fresh entry id
(efresh), the entry's stack key (src, 2k+1), and exactly the targets chosen in the input -/
theorem preAct_rec (s : FC) (ts : (Nat × Nat) → List Tgt) (pl src k : Nat) (cs : List Nat) :
    (preAct s ts (.act pl src k cs)).cc.c.ps.s.etg.head? =
      some (s.cc.c.ps.s.efresh, (src, 2 * k + 1), ts (src, 2 * k + 1)) ∧
    (preAct s ts (.act pl src k cs)).cc.c.ps.s.efresh = s.cc.c.ps.s.efresh + 1 := ⟨rfl, rfl⟩

/-- THEOREM (113.7a): two activations of the SAME ability with different choices are two entries
with distinct ids, each with its own targets (the newer is on top: the topmost copy's record) -/
theorem two_acts_own_targets (s : FC) (ts1 ts2 : (Nat × Nat) → List Tgt) (pl src k : Nat) (cs : List Nat) :
    let s2 := preAct (preAct s ts1 (.act pl src k cs)) ts2 (.act pl src k cs)
    s2.cc.c.ps.s.etg.head? = some (s.cc.c.ps.s.efresh + 1, (src, 2 * k + 1), ts2 (src, 2 * k + 1)) ∧
    recOf s2.cc.c.ps.s (src, 2 * k + 1) = some (s.cc.c.ps.s.efresh + 1, ts2 (src, 2 * k + 1)) := by
  simp [preAct, recOf]

/-- THEOREM (608.2b): an ability entry resolves with ITS record's targets, whatever the default
choice says -/
theorem tgtE_own (s : WG) (tgt) (y : Nat × Nat) (hy : isSpell y = false) (u : Nat) (ts : List Tgt)
    (h : recOf s y = some (u, ts)) : tgtE s tgt y = ts := by
  simp [tgtE, hy, h]

/-- a spell resolves with its cast choice (tgt = tgtC: the choice record) -/
theorem tgtE_spell (s : WG) (tgt) (y : Nat × Nat) (hy : isSpell y = true) : tgtE s tgt y = tgt y := by
  simp [tgtE, hy]

/-- THEOREM (115.10 + 113.7a): the activation's becomes-target events carry its entry id (u + 1),
one per target of its own record -/
theorem tgtEvs_ability (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hm : putsTgt m = true) (hp : post.c.ps.s.stack = x :: rest) (hr : rest = pre.c.ps.s.stack)
    (hs : isSpell x = false) (u : Nat) (ts : List Tgt) (hrec : recOf post.c.ps.s x = some (u, ts)) :
    tgtEvs tgt m pre post = ts.map (tgtEv x (u + 1) pre.c.ps.holder) := by
  simp [tgtEvs, hm, hp, hr, hs, hrec]

/-- 701.6a: countering entry u removes only u's record -/
theorem eraseU_others (s : WG) (u : Nat) (r) (hr : r ∈ s.etg) (hu : r.1 ≠ u) : r ∈ (eraseU s u).etg := by
  unfold eraseU; split
  · split
    · exact hr
    · simp [hr, hu]
  · exact hr

theorem eraseU_gone (s : WG) (u : Nat) (r) (hr : r ∈ (eraseU s u).etg) (hs : ∀ y, (∃ r' ∈ s.etg, r'.1 = u ∧ r'.2.1 = y) → isSpell y = false) :
    r.1 ≠ u ∨ r ∈ s.etg ∧ (s.etg.find? (·.1 == u)) = none := by
  unfold eraseU at hr; split at hr
  · rename_i r0 hf
    have hm := List.mem_of_find?_eq_some hf
    have h1 : r0.1 = u := by simpa using List.find?_some hf
    split at hr
    · rename_i hsp; have := hs r0.2.1 ⟨r0, hm, h1, rfl⟩; rw [this] at hsp; cases hsp
    · left; simp at hr; exact hr.2
  · right; exact ⟨hr, by assumption⟩

/-! ## 603.3d: trigger targets are chosen as they are put -/

/-- THEOREM (603.3d): a triggered ability put with a target the loop's rule forbids announces
nothing (no 115.10 events, so no ward) -/
theorem trig_bad_silent (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (i : Nat)
    (hw : trigOK (wtg tgt s i w) legal s.g w = false) (f : Tgt → Event) :
    (if trigOK (wtg tgt s i w) legal s.g w then (wch tgt s i w).map f else []) = [] := by simp [hw]

/-- THEOREM (603.3d): and it is taken off the stack by the announcement (one copy per bad trigger) -/
theorem trig_bad_removed (tgt legal) (cc : CC) :
    (annW tgt legal cc).c.ps.s.stack = dropAll cc.c.ps.s.stack (annBad tgt legal cc.c.ps.s) := rfl

theorem trig_bad_listed (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (j : Nat) (hw : (w, j) ∈ newW s)
    (hb : trigOK (wtg tgt s (s.ann + j) w) legal s.g w = false) (hs : isSpell w.ab = false) (hwd : isWard w.ab = false) :
    w.ab ∈ annBad tgt legal s := by
  simp only [annBad, List.mem_map, List.mem_filter]
  exact ⟨(w, j), ⟨hw, by simp [hb, hs, hwd]⟩, rfl⟩

/-- what a kept trigger satisfies: every target it was put with passed legalG -/
theorem trig_ok_targets (tgt legal) (g : Game) (s : WG) (i : Nat) (w : Waiting (Nat × Nat))
    (h : trigOK (wtg tgt s i w) legal g w = true) : ∀ t ∈ wch tgt s i w, legalG legal g w.ab.1 t = true := by
  simp only [trigOK, Bool.and_eq_true] at h
  simpa [wtg, List.all_eq_true] using h.2

theorem trig_count_registered (g : Game) (key : Nat × Nat) (minimum maximum count : Nat) :
    triggerTargetCountOK (setTriggerTargetRange g key minimum maximum) key count = true ↔
      minimum ≤ count ∧ count ≤ maximum := by
  simp [triggerTargetCountOK, setTriggerTargetRange, List.findSome?]

theorem trig_zero_targets (g : Game) (w : Waiting (Nat × Nat)) (legal) (maximum : Nat) :
    trigOK (fun _ => []) legal (setTriggerTargetRange g w.ab 0 maximum) w = true := by
  simp only [trigOK, List.length_nil, List.all_nil, Bool.and_true]
  exact (trig_count_registered g w.ab 0 maximum 0).mpr ⟨Nat.le_refl _, Nat.zero_le _⟩

/-- THEOREM (603.3d): the trigger's controller's choice input decides its targets -/
theorem wch_chosen (tgt) (s : WG) (i : Nat) (w : Waiting (Nat × Nat)) (ts : List Tgt)
    (h : s.tch.find? (fun c => c.1 == i && c.2.1 == w.ctrl) = some (i, w.ctrl, ts)) : wch tgt s i w = ts := by
  simp [wch, h]

/-- THEOREM (603.3d, at the moment of choice): every record the announcement creates is a kept
trigger whose chosen targets all passed the loop's rule (legalG, source = its object) in the state
it was put in, with a fresh entry id -/
theorem annRecs_ok (tgt legal) (s : WG) (r) (hr : r ∈ annRecs tgt legal s) :
    ∃ w j, (w, j) ∈ newW s ∧ r = (s.efresh + j, w.ab, wch tgt s (s.ann + j) w) ∧ isSpell w.ab = false ∧
      ∀ t ∈ r.2.2, legalG legal s.g r.2.1.1 t = true := by
  simp only [annRecs, List.mem_filterMap] at hr
  obtain ⟨⟨w, j⟩, hm, he⟩ := hr
  split at he
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases he
    exact ⟨w, j, hm, rfl, hc.2, trig_ok_targets tgt legal s.g s _ w hc.1⟩
  · cases he

/-- the announcement's records: the new ones (newest first) on top of the older, synced ones -/
theorem annW_etg (tgt legal) (cc : CC) : ∀ r ∈ (annW tgt legal cc).c.ps.s.etg,
    r ∈ annRecs tgt legal cc.c.ps.s ∨ r ∈ cc.c.ps.s.etg := by
  intro r hr
  simp only [annW, withEvs, setGame, List.mem_append, List.mem_reverse] at hr
  rcases hr with h | h
  · exact .inl h
  · exact .inr (syncE_sub _ _ r h)

/-! ## 608.2b: the recheck at resolution -/

/-- THEOREM (608.2b + 702.16b/702.18a/702.11b): a target that is now protected from the
resolving entry's source, has shroud, or hexproof against its controller's opponent is not acted
on by the effect (the loop resolves with `legalG`) -/
theorem res_not_affected (legal) (g : Game) (x : Nat × Nat) (ts : List Tgt) (e : EffI) (s : GO)
    (hs : objById g x.1 = some s) (t : Tgt) (ht : t ∈ ts) (hg : tgtGen g s.p t = false) :
    ¬ (maskE ts (legalG legal g x.1) e).Acts t :=
  no_illegal_target ts _ e t ht (by simp [legalG, hs, hg])

/-- THEOREM (608.2b fizzle): a spell all of whose targets are now forbidden by the general rule
(or the card rule) doesn't resolve: it goes to the graveyard and does nothing else -/
theorem res_fizzles (tbl dest tgt legal) (x : Nat × Nat) (st : WG) (s : GO) (hs : objById st.g x.1 = some s)
    (hne : (tgt x).isEmpty = false) (hl : ∀ t ∈ tgt x, legal st.g t = false ∨ tgtGen st.g s.p t = false)
    (hsp : isSpell x = true) : effT tbl dest tgt legal x st = leaveStack st x.1 .graveyard :=
  fizzles tbl dest tgt legal x st hne (fun t ht => by
    rcases hl t ht with h | h <;> simp [legalG, hs, h]) hsp

/-- a protected object target in particular -/
theorem res_prot_fizzles (tbl dest tgt legal) (x : Nat × Nat) (st : WG) (s : GO) (hs : objById st.g x.1 = some s)
    (hne : (tgt x).isEmpty = false)
    (hl : ∀ t ∈ tgt x, ∃ tid o, t = .obj tid ∧ objById st.g tid = some o ∧ protFrom st.g o s.p = true)
    (hsp : isSpell x = true) : effT tbl dest tgt legal x st = leaveStack st x.1 .graveyard :=
  res_fizzles tbl dest tgt legal x st s hs hne (fun t ht => by
    obtain ⟨tid, o, e, ho, hp⟩ := hl t ht; subst e; exact .inr (gen_prot _ _ _ o ho hp)) hsp

/-- THEOREM (601.2c/602.2b + 115.4 + 702.16b/702.18a/702.11b, whole games): in ANY run, at the
moment of choice (the state before the input that makes it):
* every spell's chosen targets are legal by the card rule and none of them is protected from the
  spell, has shroud, or has hexproof (from a quality of the spell) while controlled by an opponent
  of the spell's controller, and no player target has protection/shroud/hexproof against it;
* every activation input the flow step acts on has every target IT chose (its own choice, stored
  in its entry's record, `preAct_rec`) passing the same rule (`legalG`, source = the ability's
  object; `legalG_no_bad` unfolds it).
Triggered abilities choose as they are put (603.3d), inside the input: `annRecs_ok`. -/
theorem lrun_targets_ok (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (j : Nat) (hj : j < is.length) :
    let sj := lrun R ctr cpy dest tgt legal X a (is.take j) s
    let g := sj.cc.c.ps.s.g
    (∃ s0, Seen sj s0 ∧ let g := s0.cc.c.ps.s.g; ∀ e ∈ (lrun R ctr cpy dest tgt legal X a (is.take (j + 1)) s).chs, e ∉ sj.chs →   -- R96: g = the game the cast was looked at in (the chosen set of characteristics in use)
      ∃ src o, objById g src = some o ∧ ∀ t ∈ e.2.2.2, legal g t = true ∧
        (∀ tid x, t = .obj tid → objById g tid = some x →
          protFrom g x o.p = false ∧ hasShroud g x = false ∧ (x.p.ctrl ≠ o.p.ctrl → hexFrom g x o.p = false)) ∧
        (∀ p, t = .pl p → protPl g p o.p = false ∧ shroudPl g p = false ∧ (p ≠ o.p.ctrl → hexPl g p o.p = false))) ∧
    (∀ pl src k cs tg, is[j] = .m (.act pl src k cs) tg → sj.cc.c.ps.stepDone = false → out sj = false →
      gstep R ctr cpy dest tgt legal X a sj is[j] ≠ sj →
      ∀ t ∈ actTg (tgtC sj tgt) tg (src, 2 * k + 1), legalG legal g src t = true) := by
  have ht : is.take (j + 1) = is.take j ++ [is[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  refine ⟨?_, ?_⟩
  · rw [ht]
    simp only [lrun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨s0, hs0, h⟩ := lstep_newOK R ctr cpy dest tgt legal X a (List.foldl (lstep R ctr cpy dest tgt legal X a) s (is.take j)) is[j]
    refine ⟨s0, hs0, fun e he hn => ?_⟩
    obtain ⟨src, o, ho, hl⟩ := h e he (by rw [hs0.1]; exact hn)
    exact ⟨src, o, ho, fun t htm => ⟨(legalG_spec legal _ src t o ho (hl t htm)).1, legalG_no_bad legal _ src o ho t (hl t htm)⟩⟩
  · intro pl src k cs tg hi hd ho hne t htm
    cases hb : legalG legal _ src t with
    | true => rfl
    | false =>
      exact absurd (by rw [hi]; exact lrun_act_ok R ctr cpy dest tgt legal X a _ pl src k cs tg hd ho ⟨t, htm, hb⟩) hne

end CR.TargetRule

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
  simpa [legalG, hs] using h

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

/-- THEOREM (601.2c): one flow step never records a target the general rule forbids -/
theorem fcstep_newOK (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    NewOK legal s (fcstep R ctr cpy dest tgt legal X a s i) := by
  unfold fcstep
  split
  · split
    · apply newOK_same; cases i <;> rfl
    · exact newOK_nil legal _ _ rfl
  · cases i with
    | castC i md x tg alt adds dv =>
      simp only
      split
      · exact newOK_same legal _ _ rfl
      · rename_i o hf
        split
        · rename_i hc
          intro e he hn
          simp only at he
          split at he
          · rcases List.mem_cons.mp he with e1 | e1
            · subst e1
              obtain ⟨o', ho'⟩ := findHand_obj _ _ _ o hf
              refine ⟨o.p.id, o', ho', ?_⟩
              simp only [Bool.and_eq_true] at hc
              have := hc.1.1
              simp only [choiceOK, Bool.and_eq_true, List.all_eq_true] at this
              exact this.2
            · exact absurd e1 hn
          · exact absurd he hn
        · exact newOK_same legal _ _ rfl
    | m mv => simp only; split <;> exact newOK_same legal _ _ rfl
    | land j => simp only; split <;> exact newOK_same legal _ _ rfl
    | _ => first | exact newOK_same legal _ _ rfl | (simp only; split <;> exact newOK_same legal _ _ rfl)

theorem gstep_newOK (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    NewOK legal s (gstep R ctr cpy dest tgt legal X a s i) := by
  unfold gstep; split
  · exact newOK_same legal _ _ rfl
  · split
    · exact fcstep_newOK R ctr cpy dest tgt legal X a s _
    · exact fcstep_newOK R ctr cpy dest tgt legal X a s _

/-- THEOREM (601.2c, whole input): an input of the full game (flow step, 800.4a purge, 603.3d
announcements) records only targets that were legal by the loop's rule when they were chosen -/
theorem lstep_newOK (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    NewOK legal s (lstep R ctr cpy dest tgt legal X a s i) := by
  unfold lstep; split
  · exact newOK_same legal _ _ rfl
  · have h := gstep_newOK R ctr cpy dest tgt legal X a s i
    have e1 : (annFC R ctr cpy dest tgt legal X (purgeFC R (gstep R ctr cpy dest tgt legal X a s i))).chs =
        (gstep R ctr cpy dest tgt legal X a s i).chs := by
      unfold annFC; split <;> rfl
    intro e he hn; rw [e1] at he; exact h e he hn

/-- THEOREM (601.2c + 115.4 + 702.16b/702.18a/702.11b, whole games): in ANY run, every spell's
chosen targets, at the moment they were chosen, are legal by the card rule and none of them is
protected from the spell, has shroud, or has hexproof (from a quality of the spell) while
controlled by an opponent of the spell's controller, and no player target has protection from it -/
theorem lrun_targets_ok (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (j : Nat) (hj : j < is.length)
    (e) (he : e ∈ (lrun R ctr cpy dest tgt legal X a (is.take (j + 1)) s).chs)
    (hn : e ∉ (lrun R ctr cpy dest tgt legal X a (is.take j) s).chs) :
    let g := (lrun R ctr cpy dest tgt legal X a (is.take j) s).cc.c.ps.s.g
    ∃ src o, objById g src = some o ∧ ∀ t ∈ e.2.2.2, legal g t = true ∧
      (∀ tid x, t = .obj tid → objById g tid = some x →
        protFrom g x o.p = false ∧ hasShroud g x = false ∧ (x.p.ctrl ≠ o.p.ctrl → hexFrom g x o.p = false)) ∧
      (∀ p, t = .pl p → protPl g p o.p = false ∧ shroudPl g p = false ∧ (p ≠ o.p.ctrl → hexPl g p o.p = false)) := by
  have ht : is.take (j + 1) = is.take j ++ [is[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  rw [ht] at he
  simp only [lrun, List.foldl_append, List.foldl_cons, List.foldl_nil] at he hn ⊢
  obtain ⟨src, o, ho, hl⟩ := lstep_newOK R ctr cpy dest tgt legal X a _ is[j] e he hn
  refine ⟨src, o, ho, fun t htm => ⟨(legalG_spec legal _ src t o ho (hl t htm)).1, legalG_no_bad legal _ src o ho t (hl t htm)⟩⟩

/-! ## abilities: 602.2b (activation) and 603.3d (triggers) -/

/-- THEOREM (602.2b -> 601.2c): an activation input whose chosen targets fail the loop's target
rule (card part or protection/shroud/hexproof, source = the ability's object) changes nothing -/
theorem act_bad_refused (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (hd : s.cc.c.ps.stepDone = false) (t : Tgt) (ht : t ∈ tgt (src, k))
    (hk : k ≠ 0) (hb : legalG legal s.cc.c.ps.s.g src t = false) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs)) = s := by
  have : actTgtBad legal (tgtC s tgt) s.cc.c.ps.s.g (.act pl src k cs) = true := by
    simp only [actTgtBad, tgtC, hk, if_false, Bool.not_eq_true', List.all_eq_false]
    exact ⟨t, ht, by simp [hb]⟩
  simp [fcstep, hd, this]

/-- THEOREM (whole games, activations): in ANY run, every activation the loop accepts has all its
targets legal by the card rule and not protected/shrouded/hexproof against it at that moment:
an input with such a target is a no-op of the flow step (gstep) -/
theorem lrun_act_ok (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (hd : s.cc.c.ps.stepDone = false) (hk : k ≠ 0) (ho : out s = false)
    (hbad : ∃ t ∈ tgt (src, k), legalG legal s.cc.c.ps.s.g src t = false) :
    gstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs)) = s := by
  obtain ⟨t, ht, hb⟩ := hbad
  unfold gstep; split
  · rfl
  · rw [if_neg (by simp [ho])]; exact act_bad_refused R ctr cpy dest tgt legal X a s pl src k cs hd t ht hk hb

/-- THEOREM (603.3d): a triggered ability put on the stack with a target the loop's rule forbids
announces nothing (no 115.10 events, so no ward) -/
theorem trig_bad_silent (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (hw : trigOK tgt legal s.g w = false) :
    (if trigOK tgt legal s.g w then (tgt w.ab).map (tgtEv w.ab w.ctrl) else []) = [] := by simp [hw]

/-- THEOREM (603.3d): and it is taken off the stack by the announcement (one copy per bad trigger) -/
theorem trig_bad_removed (tgt legal) (cc : CC) :
    (annW tgt legal cc).c.ps.s.stack = dropAll cc.c.ps.s.stack (annBad tgt legal cc.c.ps.s) := rfl

theorem trig_bad_listed (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (hw : w ∈ s.plog.drop s.ann)
    (hb : trigOK tgt legal s.g w = false) (hs : isSpell w.ab = false) (hwd : isWard w.ab = false) :
    w.ab ∈ annBad tgt legal s := by
  simp only [annBad, List.mem_map, List.mem_filter]
  exact ⟨w, ⟨hw, by simp [hb, hs, hwd]⟩, rfl⟩

/-- what a kept trigger satisfies: every target passed legalG when announced -/
theorem trig_ok_targets (tgt legal) (g : Game) (w : Waiting (Nat × Nat)) (h : trigOK tgt legal g w = true) :
    ∀ t ∈ tgt w.ab, legalG legal g w.ab.1 t = true := by
  simpa [trigOK, List.all_eq_true] using h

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

end CR.TargetRule

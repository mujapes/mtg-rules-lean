import CR.PTFixed
import CR.DelayExpire
set_option linter.deprecated false
-- part 1 of CR.DelsRun (lines 17-133 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.DelsRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll


/-- s' only holds delayed triggers that s held, or new ones (uid ≥ s's counter) -/
def DR (s s' : WG) : Prop :=
  s.dfresh ≤ s'.dfresh ∧ ∀ d ∈ s'.dels, d.uid ∈ s.dels.map (·.uid) ∨ s.dfresh ≤ d.uid

theorem DR.same {s s' : WG} (h1 : s'.dels = s.dels) (h2 : s'.dfresh = s.dfresh) : DR s s' := by
  refine ⟨Nat.le_of_eq h2.symm, fun d hd => .inl ?_⟩
  rw [h1] at hd; exact List.mem_map.mpr ⟨d, hd, rfl⟩

theorem DR.of_keeps {s t : WG} (h : Lib.Keeps s t) : DR s t := DR.same h.dels h.dfresh

macro "dr_rfl" : tactic => `(tactic| exact DR.same rfl rfl)

/-- move a DR fact across states with the same delayed-trigger fields (definitionally) -/
theorem DR.mid {a a' b b' : WG} (h : DR a' b') (e3 : b.dels = b'.dels) (e4 : b.dfresh = b'.dfresh)
    (e1 : a'.dels = a.dels) (e2 : a'.dfresh = a.dfresh) : DR a b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [← e2, e4]; exact h1, fun d hd => ?_⟩
  rw [e3] at hd; rw [← e1, ← e2]; exact h2 d hd

macro "dr_by " t:term : tactic => `(tactic| (apply DR.mid ($t) <;> rfl))

theorem DR.after {a b c : WG} (h2 : DR b c) (h1 : DR a b) : DR a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun d hd => ?_⟩
  rcases h2.2 d hd with h | h
  · obtain ⟨e, he, hu⟩ := List.mem_map.mp h
    rcases h1.2 e he with h' | h'
    · exact .inl (hu ▸ h')
    · exact .inr (hu ▸ h')
  · exact .inr (Nat.le_trans h1.1 h)

/-! ## the window, resolution, priority -/

theorem wstepL_dr (abil) (s : WG) : DR s (wstepL abil s) := by
  unfold wstepL wstep; split
  · dr_rfl
  · dr_rfl

theorem window_dr (abil) (k a : Nat) (s : WG) : DR s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => DR s t)
    (fun t ht => (wstepL_dr abil t).after ht) s (by dr_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_dr (abil fx once pre) (cc : CC) : DR cc.c.ps.s (trigC abil fx once pre cc).c.ps.s := by
  refine ⟨Nat.le_add_right _ _, fun d hd => ?_⟩
  simp only [trigC, List.mem_filter, List.mem_append] at hd
  rcases hd.1 with h | h
  · exact .inl (List.mem_map.mpr ⟨d, h, rfl⟩)
  · exact .inr (numb_ge _ _ d h)

theorem begT_dr (abil p) (s : WG) {fx once mo} : DR s (begT abil p s fx once mo) := by
  refine ⟨Nat.le_refl _, fun d hd => .inl ?_⟩
  simp only [begT, List.mem_filter] at hd
  exact List.mem_map.mpr ⟨d, hd.1.1, rfl⟩

theorem auraRes_dr (ts ok x) (s : WG) : DR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> dr_rfl

theorem resolveTop_dr (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, DR s (eff x s))
    (k a : Nat) (s : WG) : DR s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · dr_rfl
  · exact (window_dr _ _ _ _).after ((hE _ _).after (DR.same rfl rfl))

theorem gpass_dr (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, DR s (eff x s)) (p : PS) :
    DR p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · dr_rfl
  · split
    · dr_rfl
    · dr_by resolveTop_dr abil eff hE _ _ _

theorem leaveStack_dr (s : WG) (t : Nat) (z : Zone) : DR s (leaveStack s t z) := by dr_rfl

theorem copyWG_dr (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : DR s (copyWG s t c lastKnown) :=
  DR.of_keeps (Lib.copyWG_keeps s t c lastKnown)

theorem effOf_dr (tbl : (Nat × Nat) → EffI) (x) (s : WG) : DR s (effOf tbl x s) := by dr_rfl

theorem counterWG_dr (s : WG) (t : Nat) : DR s (counterWG s t) := by
  unfold counterWG
  dsimp only
  split
  · dr_rfl
  · split <;> dr_rfl

theorem effC_dr (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : DR s (effC tbl x s) := by
  unfold effC; split
  · dr_rfl
  · exact (counterWG_dr _ _).after (effOf_dr _ x s)

theorem effCC_dr (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    DR s (effCC tbl x s) := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (DR s)
      (fun t c lastKnown _ h => (copyWG_dr t _ (some c) lastKnown).after h) (effC_dr _ x s)
  · exact (copyWG_dr _ _ _).after (effC_dr _ x s)

theorem sxoRun_dr (s : WG) : DR s (sxoRun s) :=
  sxoRun_ind (DR) (fun _ => by dr_rfl) (fun _ _ _ a b => b.after a) (fun _ => by dr_rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_dr _ _ _
      · exact (show DR (leaveStack t q.1 .exile) _ by dr_rfl).after (leaveStack_dr _ _ _)
    · exact leaveStack_dr _ _ _) s

theorem effF_dr (tbl dest) (x) (s : WG) : DR s (effF tbl dest x s) := by
  unfold effF; split
  · obtain ⟨_, _, _, frame⟩ :=
      resolveSpellExit_frame s.g (sxoRun (effCC tbl x s)) x.1 (dest x.1)
    rw [frame]
    simpa only [resolveSpellMove, DR] using
      (leaveStack_dr (sxoRun (effCC tbl x s)) x.1 (spellResolutionZone s.g x.1 (dest x.1))).after ((sxoRun_dr _).after (effCC_dr tbl x s))
  · exact (sxoRun_dr _).after (effCC_dr tbl x s)

theorem effT0_dr (tbl dest tgt legal) (x) (s : WG) : DR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · dr_rfl
    · split
      · exact counterWG_dr s (wardTgt x).1
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; dr_rfl
  split
  · exact (auraRes_dr _ _ _ _).after ((effF_dr _ dest x _).after (show DR s (if isSpell x then s else curSet x (tgt x) legal s) by split <;> dr_rfl))
  · split <;> dr_rfl

theorem effT_dr (tbl dest tgt legal) (x) (s : WG) : DR s (effT tbl dest tgt legal x s) :=
  effT0_dr tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_dr (cost sorc mp) (c : CS) (pl i : Nat) : DR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s :=
  DR.of_keeps (Lib.cast_keeps cost sorc mp c pl i)

end CR.DelsRun

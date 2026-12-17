import CR.AnnRun
import CR.TargetRule
set_option linter.deprecated false
-- part 1 of CR.EtgRun (lines 20-138 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.EtgRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents
open CR.TargetRule CR.AnnRun


abbrev Rec := Nat × (Nat × Nat) × List Tgt

/-- r was chosen in a state w (entry counter at least e, at most r's id) with all targets legal -/
def Born (L : Game → Tgt → Bool) (e : Nat) (r : Rec) : Prop :=
  ∃ w : WG, e ≤ w.efresh ∧ w.efresh ≤ r.1 ∧ ∀ t ∈ r.2.2, legalG L w.g r.2.1.1 t = true

/-- t's records are s's or were born legal after s -/
def ER (L : Game → Tgt → Bool) (s t : WG) : Prop :=
  s.efresh ≤ t.efresh ∧ ∀ r ∈ t.etg, r ∈ s.etg ∨ Born L s.efresh r

variable {L : Game → Tgt → Bool}

theorem Born.mono {e e' : Nat} {r : Rec} (h : Born L e r) (he : e' ≤ e) : Born L e' r := by
  obtain ⟨w, h1, h2, h3⟩ := h; exact ⟨w, Nat.le_trans he h1, h2, h3⟩

theorem ER.same {s s' : WG} (h1 : s'.etg = s.etg) (h2 : s'.efresh = s.efresh) : ER L s s' :=
  ⟨h2 ▸ Nat.le_refl _, fun _ hr => .inl (h1 ▸ hr)⟩

theorem ER.of_keeps {s t : WG} (h : Lib.Keeps s t) : ER L s t := ER.same h.etg h.efresh

macro "er_rfl" : tactic => `(tactic| exact ER.same rfl rfl)

theorem ER.mid {a a' b b' : WG} (h : ER L a' b') (e3 : b.etg = b'.etg) (e4 : b.efresh = b'.efresh)
    (e1 : a'.etg = a.etg) (e2 : a'.efresh = a.efresh) : ER L a b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [e4, ← e2]; exact h1, fun r hr => ?_⟩
  rw [e3] at hr; rw [← e1, ← e2]; exact h2 r hr

macro "er_by " t:term : tactic => `(tactic| (apply ER.mid ($t) <;> rfl))

theorem ER.after {a b c : WG} (h2 : ER L b c) (h1 : ER L a b) : ER L a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun r hr => ?_⟩
  rcases h2.2 r hr with h | h
  · exact h1.2 r h
  · exact .inr (h.mono h1.1)

/-! ## the two places records are born -/

/-- annW (603.3d): new records are kept triggers, legal in the state announced in -/
theorem annW_er (tgt L) (cc : CC) : ER L cc.c.ps.s (annW tgt L cc).c.ps.s := by
  refine ⟨Nat.le_add_right _ _, fun r hr => ?_⟩
  rcases annW_etg tgt L cc r hr with h | h
  · obtain ⟨w, j, _, e, _, hl⟩ := annRecs_ok tgt L _ r h
    exact .inr ⟨cc.c.ps.s, Nat.le_refl _, by rw [e]; exact Nat.le_add_right _ _, hl⟩
  · exact .inl h

/-- preAct (602.2b): the activation's record, made only when its targets passed legalG -/
theorem preAct_er (s : FC) (ts : (Nat × Nat) → List Tgt) (mv : Move)
    (h : actTgtBad L ts s.cc.c.ps.s.g mv = false) : ER L s.cc.c.ps.s (preAct s ts mv).cc.c.ps.s := by
  unfold preAct; split
  · rename_i src k _
    refine ⟨Nat.le_succ _, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with e | e
    · subst e
      simp only [actTgtBad, Bool.not_eq_false', List.all_eq_true] at h
      exact .inr ⟨s.cc.c.ps.s, Nat.le_refl _, Nat.le_refl _, h⟩
    · exact .inl (syncE_sub _ _ r e)
  · er_rfl

theorem eraseU_er (s : WG) (u : Nat) : ER L s (eraseU s u) := by
  unfold eraseU; split
  · split
    · er_rfl
    · exact ⟨Nat.le_refl _, fun r hr => .inl (List.mem_filter.mp hr).1⟩
  · er_rfl

theorem sbaFix_etg (abil) (s : WG) :
    (sbaFix (wsys abil).toSBASys s).etg = s.etg ∧ (sbaFix (wsys abil).toSBASys s).efresh = s.efresh := by
  refine sbaFix_pres _ (fun t => t.etg = s.etg ∧ t.efresh = s.efresh) ?_ s ⟨rfl, rfl⟩
  intro t ht
  show (wstepL abil t).etg = s.etg ∧ (wstepL abil t).efresh = s.efresh
  unfold wstepL; split
  · unfold wstep; split <;> exact ht
  · exact ht

/-! ## the window, resolution, priority -/

theorem wstepL_er (abil) (s : WG) : ER L s (wstepL abil s) := by
  unfold wstepL wstep; split
  · er_rfl
  · er_rfl

theorem window_er (abil) (k a : Nat) (s : WG) : ER L s (window (wsys abil) k a s) := by
  have := sbaFix_etg abil s
  exact ER.same this.1 this.2

theorem trigC_er (abil fx once pre) (cc : CC) : ER L cc.c.ps.s (trigC abil fx once pre cc).c.ps.s := by er_rfl

theorem begT_er (abil p) (s : WG) {fx once mo} : ER L s (begT abil p s fx once mo) := by
  unfold begT; er_rfl

theorem auraRes_er (ts ok x) (s : WG) : ER L s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> er_rfl

theorem resolveTop_er (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, ER L s (eff x s))
    (k a : Nat) (s : WG) : ER L s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · er_rfl
  · exact (window_er _ _ _ _).after ((hE _ _).after (ER.same rfl rfl))

theorem gpass_er (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, ER L s (eff x s)) (p : PS) :
    ER L p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · er_rfl
  · split
    · er_rfl
    · er_by resolveTop_er abil eff hE _ _ _

theorem leaveStack_er (s : WG) (t : Nat) (z : Zone) : ER L s (leaveStack s t z) := by er_rfl

theorem copyWG_er (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : ER L s (copyWG s t c lastKnown) :=
  ER.of_keeps (Lib.copyWG_keeps s t c lastKnown)

theorem effOf_er (tbl : (Nat × Nat) → EffI) (x) (s : WG) : ER L s (effOf tbl x s) := by er_rfl

theorem counterWG_er (s : WG) (t : Nat) : ER L s (counterWG s t) := by
  unfold counterWG
  dsimp only
  split
  · er_rfl
  · split <;> er_rfl

theorem effC_er (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : ER L s (effC tbl x s) := by
  unfold effC; split
  · er_rfl
  · exact (counterWG_er _ _).after (effOf_er _ x s)

end CR.EtgRun

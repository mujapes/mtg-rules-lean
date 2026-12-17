import CR.ReplIdle
import CR.ReplRules
/-!
# Core item 2, round 7: rules of the one step that need the event type below the SBA round

* 614.17c: an event that can't happen (a "can't" row, act 11, tier 1 = right after the 616.1a
  self-replacements) can only be modified by self-replacement effects; no other replacement or prevention
  effect applies to it (`cant_wins`).
-/
namespace CR.ReplR7
open CR CR.Gm CR.ReplOne CR.ReplGame CR.ReplIdle

/-- the only rows of tier 1 are "can't" rows: they make the event not happen -/
theorem tier1_none {g : Game} {r : Rep REv} (hr : r ∈ rows g) (h1 : r.tier = 1) (e : REv) : r.rewrite e = none := by
  rcases mem_rows hr with ⟨k, rr, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩
  · simp only [rowRep] at h1 ⊢
    have ha : rr.act = 11 := by
      unfold tierOf at h1; split at h1
      · omega
      · split at h1
        · assumption
        · split at h1
          · omega
          · split at h1
            · omega
            · split at h1 <;> omega
    simp [rwT, rw, ha]
  · simp [regRow] at h1
  · simp [shRow] at h1

/-- THEOREM (614.17c): when a "can't" row applies to an event and no self-replacement (614.15) does, the
event does not happen: no other replacement or prevention effect gets to modify it -/
theorem cant_wins (g : Game) (e : REv) (r : Rep REv) (hr : r ∈ rows g) (ha : r.applies e = true) (h1 : r.tier = 1)
    (hs : ∀ q ∈ rows g, q.applies e = true → q.tier ≠ 0) : replG g e = none := by
  cases found : attractionRule g e with
  | none =>
    apply ReplRules.replG_cant g e ⟨r, hr, ha⟩ _ found
    intro c hc
    have hl := ReplRules.cands_lowest hc r hr ha
    have hm := ReplRules.mem_cands hc
    have h0 := hs c hm.1 hm.2
    exact tier1_none hm.1 (by omega) e
  | some intrinsic =>
    have rMember := List.mem_append_left [intrinsic] hr
    apply attractionReplacement_cancel g e intrinsic found ⟨r, rMember, ha⟩
    intro c hc
    have lowest := (CR.cands_lowest _ _ c hc).2 r rMember ha
    rw [h1] at lowest
    have member : c ∈ rows g := by
      rcases List.mem_append.mp (CR.cands_sub _ _ c hc) with ordinary | extra
      · exact ordinary
      · have equal : c = intrinsic := by simpa using extra
        rw [equal, attractionRule_tier g e intrinsic found] at lowest
        omega
    have nonzero := hs c member (CR.cands_lowest _ _ c hc).1
    exact tier1_none member (by omega) e

end CR.ReplR7

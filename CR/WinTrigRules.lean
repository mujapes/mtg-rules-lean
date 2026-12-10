import CR.GameValidAllP2
/-!
# R33 core pass (a), GAPS 332: the SBA-round trigger window applies the loop's Rules (603.2d, 603.2h)
# and fixes the mode of a modal trigger as it is put on the stack (603.3c)

The window state WG carries `wmore` (= Rules.tmore), `wonce` (= Rules.tonce) and `wmode` (the mode a
controller picks for a modal trigger), like it carries the P/T and type rules. An SBA round (wstep)
now filters and multiplies what it triggered exactly as the loop's trigNew does after a move; the
window's put-on-stack step (withStack) appends each modal trigger with its mode to `modes`, and no
SBA round changes that log.
-/
namespace CR.WinTrigRules
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (603.2d/h): with the loop's Rules in the window, an SBA round adds exactly what the loop's
trigNew adds for the same board change (R36: both kept where the intervening if holds, 603.4) -/
theorem wnew_eq_trigNew (abil : GO → List GPat) (s : WG) (pre g : Game) (evs : List Event) :
    wnew s g (collect abil pre g evs) = (trigNew abil s.wmore s.wonce pre g evs).filter (fun w => s.wif w.ab g) := rfl

/-- THEOREM: no extra-trigger effects and no once-each-turn abilities: the window is as before R33 -/
theorem wnew_plain (s : WG) (g : Game) (l : List (Waiting (Nat × Nat)))
    (hm : s.wmore g = []) (ho : ∀ k, s.wonce k = false) (hi : ∀ k, s.wif k g = true) : wnew s g l = l := by
  simp [wnew, TrigMulti.more, TrigMulti.onceT, hm, ho, hi, TrigMulti.extra]

/-- THEOREM (603.2h in an SBA round): a once-each-turn ability whose action its controller took this
turn is not put among the waiting triggers by the round -/
theorem wnew_once_blocks (s : WG) (g : Game) (l : List (Waiting (Nat × Nat))) (w : Waiting (Nat × Nat))
    (ho : s.wonce w.ab = true) (hd : wdone g w.ctrl w.ab = true) : w ∉ wnew s g l := fun h =>
  TrigMulti.onceT_blocks _ _ l w ho hd (TrigMulti.more_sub _ _ w (List.mem_filter.mp h).1)

/-- THEOREM: everything an SBA round adds was triggered by it (nothing invented) -/
theorem wstep_new_sub (abil : GO → List GPat) (s : WG) (w : Waiting (Nat × Nat))
    (h : w ∈ (wstep abil s).pend) : w ∈ s.pend ∨ ∃ evs, w ∈ collect abil s.g (step s.g) evs := by
  unfold wstep at h; split at h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr ⟨_, wnew_sub _ _ _ w h⟩
  · exact .inl h

/-- THEOREM (603.3c): SBA rounds never change the recorded modes -/
theorem wstep_modes (abil : GO → List GPat) (s : WG) : (wstep abil s).modes = s.modes := by
  unfold wstep; split <;> rfl

theorem wstepL_modes (abil : GO → List GPat) (s : WG) : (wstepL abil s).modes = s.modes := by
  unfold wstepL; split
  · exact wstep_modes abil _
  · rfl

/-- THEOREM (603.3c): putting the waiting triggers on the stack records, after the earlier ones, the mode
chosen for each modal one on the board it is put from; earlier records are kept unchanged -/
theorem put_modes (abil : GO → List GPat) (s : WG) (st : List (Nat × Nat)) :
    ((wsys abil).withStack s st).modes = s.modes ++ modeRec s (lay s.tyOf s.ty s.pt s.g) := rfl

/-- THEOREM (603.3c): a waiting modal trigger is recorded with the mode its controller chose -/
theorem put_mode_of (abil : GO → List GPat) (s : WG) (st : List (Nat × Nat)) (w : Waiting (Nat × Nat)) (m : Nat)
    (hw : w ∈ s.pend) (hl : s.wlegal (lay s.tyOf s.ty s.pt s.g) w.ab = true) (hm : s.wmode (lay s.tyOf s.ty s.pt s.g) w.ab = some m) :
    (w, m) ∈ ((wsys abil).withStack s st).modes := by
  rw [put_modes]; refine List.mem_append_right _ ?_
  simp only [modeRec, List.mem_filterMap]; exact ⟨w, List.mem_filter.mpr ⟨hw, hl⟩, by simp [hm]⟩

/-- THEOREM: non-modal triggers record nothing -/
theorem put_nonmodal (s : WG) (g : Game) (h : ∀ k, s.wmode g k = none) : modeRec s g = [] := by
  simp [modeRec, h]


/-! ## R34: 603.3c "if no mode is chosen, the ability is removed from the stack"

`WG.wlegal g k = false`: triggered ability k is modal and none of its modes can be chosen on board g
(an illegal mode can't be chosen, e.g. no legal targets). The window's put step (wsys.pend / withStack)
leaves such a trigger out: it is never put on the stack, logged (plog) or given a mode. -/

/-- THEOREM (603.3c): a waiting trigger with no legal mode is not among the abilities the window puts on the stack -/
theorem nomode_not_put (abil : GO → List GPat) (s : WG) (w : Waiting (Nat × Nat))
    (hl : s.wlegal (lay s.tyOf s.ty s.pt s.g) w.ab = false) : w ∉ (wsys abil).pend s := by
  intro h
  have h' := (chosen_perm s.g _).mem_iff.mp h
  have := (List.mem_filter.mp h').2
  rw [hl] at this; exact Bool.false_ne_true this

/-- THEOREM (603.3c): a waiting trigger with a legal mode (or not modal) is put as before -/
theorem legal_put (abil : GO → List GPat) (s : WG) (w : Waiting (Nat × Nat)) (hw : w ∈ s.pend)
    (hl : s.wlegal (lay s.tyOf s.ty s.pt s.g) w.ab = true) : w ∈ (wsys abil).pend s :=
  (chosen_perm s.g _).mem_iff.mpr (List.mem_filter.mpr ⟨hw, hl⟩)

/-- THEOREM (603.3c, 603.3d): the removed trigger is not logged as put on the stack, and gets no mode -/
theorem nomode_not_logged (abil : GO → List GPat) (s : WG) (st : List (Nat × Nat)) (w : Waiting (Nat × Nat))
    (hn : w ∉ s.plog) (hl : s.wlegal (lay s.tyOf s.ty s.pt s.g) w.ab = false) :
    w ∉ ((wsys abil).withStack s st).plog ∧ ∀ m, (w, m) ∉ ((wsys abil).withStack s st).modes.drop s.modes.length := by
  refine ⟨?_, ?_⟩
  · show w ∉ s.plog ++ s.pend.filter _
    intro h; rcases List.mem_append.mp h with h | h
    · exact hn h
    · have := (List.mem_filter.mp h).2; rw [hl] at this; exact Bool.false_ne_true this
  · intro m h
    rw [put_modes, List.drop_left] at h
    simp only [modeRec, List.mem_filterMap] at h
    obtain ⟨x, hx, hm⟩ := h
    have hxl := (List.mem_filter.mp hx).2
    cases e : s.wmode (lay s.tyOf s.ty s.pt s.g) x.ab <;> simp [e] at hm
    obtain ⟨rfl, -⟩ := hm; rw [hl] at hxl; exact Bool.false_ne_true hxl

/-- THEOREM: when every trigger has a legal mode the window puts exactly what it put before R34 -/
theorem all_legal (abil : GO → List GPat) (s : WG) (h : ∀ k, s.wlegal (lay s.tyOf s.ty s.pt s.g) k = true) :
    (wsys abil).pend s = chosen s.g s.pend := by
  show chosen s.g (s.pend.filter _) = _
  rw [List.filter_eq_self.mpr (fun w _ => h w.ab)]

/-- THEOREM (603.3c): the window still leaves nothing waiting before priority (117.5), removed or put -/
theorem nomode_window_clear (abil : GO → List GPat) (n active : Nat) (s : WG) :
    (window (wsys abil) n active s).pend = [] := (game_window_ready abil n active s).2

end CR.WinTrigRules

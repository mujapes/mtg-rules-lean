import CR.GameValidAllP2
/-!
# 708.9 and 712.11a ON THE LOOP (R33 core pass (d), GAPS 315/331)

After every move the loop's trigger step `trigC` first runs `EnterTF.postMove`:
* 708.9: every face-down permanent that left the battlefield, and every face-down spell that left the
  stack for a zone other than the battlefield, is revealed (record tag 1 + Event.ext 1, so a trigger
  can see the reveal); no rules record has to attach it any more.
* 712.11a: a card marked "enters transformed" (tag 6) that the move put onto the battlefield has its
  back face up as the new permanent (Game.tback), before the move's triggers are collected.
Objects, the object counter and players are untouched (postMove updates only evs, ext, tback).
-/
namespace CR.PostMoveLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.EnterTF

theorem trigC_ext (abil fx once pre) (cc : CC) :
    (trigC abil fx once pre cc).c.ps.s.g.ext = (RevealLoop.revealAll cc.c.ps.s.g).ext := rfl

theorem trigC_tback (abil fx once pre) (cc : CC) :
    (trigC abil fx once pre cc).c.ps.s.g.tback =
      (entered (RevealLoop.revealAll cc.c.ps.s.g) ((RevealLoop.revealAll cc.c.ps.s.g).evs.drop pre.evs.length)).map (·, 1)
        ++ (RevealLoop.revealAll cc.c.ps.s.g).tback := rfl

theorem trigC_objs (abil fx once pre) (cc : CC) : (trigC abil fx once pre cc).c.ps.s.g.objs = cc.c.ps.s.g.objs := rfl

/-- THEOREM (708.9 on the loop): after any move, a face-down object whose leaving (battlefield to another
zone, or stack to a zone other than the battlefield) is in the game's log is revealed -/
theorem loop_reveals (abil fx once pre) (cc : CC) (old new : Nat) (frm to : Zone)
    (he : Event.zone old new frm to ∈ cc.c.ps.s.g.evs) (hd : (downOf cc.c.ps.s.g old).isSome = true)
    (hm : (frm = .battlefield ∧ to ≠ .battlefield) ∨ (frm = .stack ∧ to ≠ .battlefield)) :
    (old : Int) ∈ (Ext.get (trigC abil fx once pre cc).c.ps.s.g RevealLoop.revTag).filterMap (·.head?) := by
  have := RevealLoop.revealE_records cc.c.ps.s.g old new frm to he hd hm
  exact this

/-- the reveal writes only its own tag -/
theorem revealOne_other (g : Game) (i t : Nat) (ht : t ≠ RevealLoop.revTag) :
    Ext.get (RevealLoop.revealOne g i) t = Ext.get g t := by
  unfold RevealLoop.revealOne; split
  · rfl
  · simp [Ext.emit, Ext.get, Ext.put, ht]

theorem revealAll_other (g : Game) (t : Nat) (ht : t ≠ RevealLoop.revTag) :
    Ext.get (RevealLoop.revealAll g) t = Ext.get g t := by
  unfold RevealLoop.revealAll
  suffices ∀ (l : List Nat) (g : Game), Ext.get (l.foldl RevealLoop.revealOne g) t = Ext.get g t from this _ g
  intro l; induction l with
  | nil => intro g; rfl
  | cons i l ih => intro g; simp only [List.foldl_cons]; rw [ih, revealOne_other g i t ht]

theorem revealAll_evs (g : Game) : ∃ l, (RevealLoop.revealAll g).evs = g.evs ++ l := by
  unfold RevealLoop.revealAll
  suffices ∀ (l : List Nat) (g : Game), ∃ k, (l.foldl RevealLoop.revealOne g).evs = g.evs ++ k from this _ g
  intro l; induction l with
  | nil => intro g; exact ⟨[], by simp⟩
  | cons i l ih =>
    intro g; obtain ⟨k, hk⟩ := ih (RevealLoop.revealOne g i); simp only [List.foldl_cons]; rw [hk]
    unfold RevealLoop.revealOne; split
    · exact ⟨k, rfl⟩
    · exact ⟨Event.ext RevealLoop.revTag [(i : Int)] :: k, by simp [Ext.emit, Ext.put]⟩

/-- the post-move marks only append events -/
theorem mem_drop_post (g : Game) (n0 n : Nat) (e : Event) (h : e ∈ g.evs.drop n) : e ∈ (postMove g n0).evs.drop n := by
  obtain ⟨l, hl⟩ := revealAll_evs g
  show e ∈ (RevealLoop.revealAll g).evs.drop n
  rw [hl]
  by_cases hn : n ≤ g.evs.length
  · rw [List.drop_append_of_le_length hn]; exact List.mem_append_left _ h
  · rw [List.drop_eq_nil_of_le (by omega)] at h; cases h

/-- THEOREM (712.11a on the loop): a card marked to enter transformed that this move put onto the
battlefield is, as the new permanent, back face up when the move's triggers are collected -/
theorem loop_enters_transformed (abil fx once pre) (cc : CC) (old new : Nat) (frm : Zone)
    (hn : pre.evs.length ≤ cc.c.ps.s.g.evs.length)
    (he : Event.zone old new frm .battlefield ∈ cc.c.ps.s.g.evs.drop pre.evs.length)
    (hk : marked cc.c.ps.s.g old = true) :
    (new, 1) ∈ (trigC abil fx once pre cc).c.ps.s.g.tback := by
  rw [trigC_tback]; refine List.mem_append_left _ (List.mem_map.mpr ⟨new, ?_, rfl⟩)
  obtain ⟨l, hl⟩ := revealAll_evs cc.c.ps.s.g
  have hk' : marked (RevealLoop.revealAll cc.c.ps.s.g) old = true := by
    unfold marked; rw [revealAll_other _ _ (by decide)]; exact hk
  refine List.mem_filterMap.mpr ⟨Event.zone old new frm .battlefield, ?_, (by show (if marked (RevealLoop.revealAll cc.c.ps.s.g) old then some new else none) = some new; rw [hk']; rfl)⟩
  rw [hl, List.drop_append_of_le_length hn]; exact List.mem_append_left _ he

/-- THEOREM: nothing else enters transformed: every back-face entry the step adds comes from a marked card -/
theorem entered_marked (g : Game) (evs : List Event) (i : Nat) (h : i ∈ entered g evs) :
    ∃ old frm, Event.zone old i frm .battlefield ∈ evs ∧ marked g old = true := by
  obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp h
  cases e with
  | zone old new frm to =>
    cases to <;> first | (cases hx; done) | skip
    all_goals (by_cases hm : marked g old = true <;> simp [hm] at hx)
    all_goals (subst hx; exact ⟨old, frm, he, hm⟩)
  | _ => cases hx

end CR.PostMoveLoop

import CR.Game
import CR.Turn
import CR.GameActivate
import CR.GameCards
import CR.GameCast
import CR.GameCombatStep
import CR.GameAttach
import CR.GameMove
import CR.GamePass
import CR.GameSpell
import CR.GameTap
import CR.GameToken
import CR.PrepareOne
-- part 1 of CR.GameValid (lines 21-250 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValid
open CR.Gm CR.SB


def Valid₁ (g : Game) : Prop := ∀ o ∈ g.objs, o.p.id < g.fresh

theorem act_id (V : G) (o o' : GO) (h : Gm.act V o = some o') : o'.p.id = o.p.id := by
  unfold Gm.act at h
  by_cases hb : onBf o = true
  · rw [if_pos hb] at h
    by_cases hd : dies V o.p = true
    · rw [if_pos hd] at h
      by_cases h1 : (V.dout o.p.id == 1 && dmgOnly V o) = true
      · rw [if_pos h1] at h; cases h; rfl
      rw [if_neg h1] at h
      by_cases h2 : (V.dout o.p.id == 2 && dmgOnly V o) = true
      · rw [if_pos h2] at h; cases h; rfl
      rw [if_neg h2] at h
      by_cases h3 : (V.dout o.p.id == 3 && dmgOnly V o && o.p.ctrs.contains SB.CK.shield) = true
      · rw [if_pos h3] at h; cases h; rfl
      rw [if_neg h3] at h; cases h; simp
    · rw [if_neg hd] at h; cases h; simp [fixP, annihilate]; try split <;> rfl
  · rw [if_neg hb] at h
    split at h
    · cases h
    · split at h <;> cases h <;> simp

theorem run_bound (V : G) : ∀ (f : Nat) (l : List GO), (∀ o ∈ l, o.p.id < f) →
    ∀ o ∈ (run V f l).1, o.p.id < (run V f l).2.2
  | _, [], _, o, h => by simp [run] at h
  | f, x :: xs, hl, o, h => by
    have hx := hl x (by simp)
    have hxs : ∀ o ∈ xs, o.p.id < f := fun o ho => hl o (by simp [ho])
    simp only [run] at h ⊢
    cases ha : Gm.act V x with
    | none => simp only [ha] at h ⊢; exact run_bound V f xs hxs o h
    | some x' =>
      simp only [ha] at h ⊢
      split at h
      · rename_i hz; simp only [hz, ite_true]
        simp only [List.mem_cons] at h; rcases h with h | h
        · rw [h]; have := act_id V x x' ha; have := run_mono V f xs; omega
        · exact run_bound V f xs hxs o h
      · rename_i hz; simp only [hz, ite_false]
        simp only [List.mem_cons] at h; rcases h with h | h
        · subst h; simp; have := run_mono V (f+1) xs; omega
        · exact run_bound V (f+1) xs (fun o ho => Nat.lt_succ_of_lt (hxs o ho)) o h

theorem step_valid (g : Game) (h : Valid₁ g) : Valid₁ (Gm.step g) := by
  unfold Gm.step; split
  · intro o ho
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp ho
    exact Nat.lt_of_lt_of_le (run_bound _ _ _ h old hOld) (Nat.le_add_right _ _)
  · exact h

/-- every output id is an old id from the input, or a new one ≥ f -/
theorem run_ids (V : G) : ∀ (f : Nat) (l : List GO), ∀ o ∈ (run V f l).1,
    (∃ x ∈ l, o.p.id = x.p.id) ∨ f ≤ o.p.id
  | _, [], o, h => by simp [run] at h
  | f, x :: xs, o, h => by
    simp only [run] at h
    cases ha : Gm.act V x with
    | none =>
      simp only [ha] at h
      rcases run_ids V f xs o h with ⟨y, hy, e⟩ | e
      · exact Or.inl ⟨y, by simp [hy], e⟩
      · exact Or.inr e
    | some x' =>
      simp only [ha] at h
      split at h
      · simp only [List.mem_cons] at h; rcases h with h | h
        · exact Or.inl ⟨x, by simp, by rw [h]; exact act_id V x x' ha⟩
        · rcases run_ids V f xs o h with ⟨y, hy, e⟩ | e
          · exact Or.inl ⟨y, by simp [hy], e⟩
          · exact Or.inr e
      · simp only [List.mem_cons] at h; rcases h with h | h
        · rw [h]; exact Or.inr (by simp)
        · rcases run_ids V (f+1) xs o h with ⟨y, hy, e⟩ | e
          · exact Or.inl ⟨y, by simp [hy], e⟩
          · exact Or.inr (by omega)

/-- invariant 2: ids pairwise distinct -/
def Valid₂ (g : Game) : Prop := (g.objs.map (·.p.id)).Nodup

theorem run_nodup (V : G) : ∀ (f : Nat) (l : List GO), (∀ o ∈ l, o.p.id < f) →
    (l.map (·.p.id)).Nodup → ((run V f l).1.map (·.p.id)).Nodup
  | _, [], _, _ => by simp [run]
  | f, x :: xs, hl, hn => by
    have hx := hl x (by simp)
    have hxs : ∀ o ∈ xs, o.p.id < f := fun o ho => hl o (by simp [ho])
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨hxn, hn⟩ := hn
    simp only [run]
    cases ha : Gm.act V x with
    | none => exact run_nodup V f xs hxs hn
    | some x' =>
      simp only
      split
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, run_nodup V f xs hxs hn⟩
        rintro ⟨o, ho, e⟩
        rw [act_id V x x' ha] at e
        rcases run_ids V f xs o ho with ⟨y, hy, e2⟩ | e2
        · exact hxn ⟨y, hy, by rw [← e2, e]⟩
        · omega
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, run_nodup V (f+1) xs (fun o ho => Nat.lt_succ_of_lt (hxs o ho)) hn⟩
        rintro ⟨o, ho, e⟩
        rcases run_ids V (f+1) xs o ho with ⟨y, hy, e2⟩ | e2
        · have := hxs y hy; omega
        · omega

theorem step_valid₂ (g : Game) (h1 : Valid₁ g) (h2 : Valid₂ g) : Valid₂ (Gm.step g) := by
  unfold Gm.step; split
  · simpa only [Valid₂, List.map_map, Function.comp_def, sbaTimestampObject_id] using
      run_nodup _ _ _ h1 h2
  · exact h2

/-- invariant 3 (holds whenever SBAs are settled, 704.3): every attachment on the battlefield
points at an object on the battlefield. Not a per-step invariant: SBAs are simultaneous, so a host
leaving in the same check is caught by the next check (704.3 loop). -/
def Valid₃ (g : Game) : Prop :=
  ∀ o ∈ g.objs, onBf o = true → ∀ t, o.p.attached = some t → ∃ x ∈ g.objs, onBf x = true ∧ x.p.id = t

theorem settled_valid₃ (g : Game) : Valid₃ (sbaFix sys g) := by
  have hs := (settled g).2
  intro o ho hb t ht
  have hbf : o.p ∈ (bfView (sbaFix sys g)).bf := by
    simp only [bfView, bfViewB, List.mem_map, List.mem_filter]; exact ⟨o, ⟨ho, hb⟩, rfl⟩
  simp only [SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at hs
  have hd := hs.1.2 o.p hbf
  have hc := hs.2 o.p hbf
  have pres : (bfView (sbaFix sys g)).bf.any (fun x => x.id == t) = true := by
    by_cases ha : o.p.aura = true
    · have h5 : (bfView (sbaFix sys g)).bf.any (fun x => x.id == t && SB.hostA o.p x) = true := by
        simp only [dies, ht, ha] at hd
        cases h5 : (bfView (sbaFix sys g)).bf.any (fun x => x.id == t && SB.hostA o.p x)
        · simp [h5] at hd
        · rfl
      obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h5
      exact List.any_eq_true.mpr ⟨y, hy, by simp only [Bool.and_eq_true] at e; exact e.1⟩
    · simp only [chg, unatt, ht] at hc; simp_all [SB.present]
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp pres
  simp only [bfView, bfViewB, List.mem_map, List.mem_filter] at hy
  obtain ⟨x, ⟨hx, hxb⟩, rfl⟩ := hy
  exact ⟨x, hx, hxb, by simpa using e⟩

/-! ## zone moves (400.7): remove the old id, append a new object with the fresh id -/

def Valid12 (g : Game) : Prop := Valid₁ g ∧ Valid₂ g

theorem freshMove (objs : List GO) (f t : Nat) (n : GO) (hn : n.p.id = f)
    (h1 : ∀ o ∈ objs, o.p.id < f) (h2 : (objs.map (·.p.id)).Nodup) :
    (∀ o ∈ objs.filter (fun x => x.p.id != t) ++ [n], o.p.id < f + 1) ∧
    ((objs.filter (fun x => x.p.id != t) ++ [n]).map (·.p.id)).Nodup := by
  constructor
  · intro o ho; simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨ho, _⟩ | rfl
    · have := h1 o ho; omega
    · omega
  · have sub : ((objs.filter (fun x => x.p.id != t)).map (·.p.id)).Sublist (objs.map (·.p.id)) :=
      (List.filter_sublist).map _
    rw [List.map_append]
    rw [List.nodup_append]
    refine ⟨sub.nodup h2, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨o, ⟨ho, _⟩, rfl⟩ := ha
    intro e
    have := h1 o ho; omega

theorem moveBf_valid (g : Game) (t : Nat) (z : Zone) (h : Valid12 g) : Valid12 (moveBf g t z) := by
  unfold moveBf; split
  · exact h
  · exact freshMove g.objs g.fresh t _ (by simp) h.1 h.2

theorem moveTo_valid (g : Game) (o : GO) (z : Zone) (h : Valid12 g) : Valid12 (moveTo g o z) := by
  unfold moveTo
  exact freshMove g.objs g.fresh o.p.id _ (by simp [Perm.setF]) h.1 h.2

/-! ## in-place moves (mill, discard: firstTo) and token creation -/

theorem firstTo_ids (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event),
    firstTo q z f l = some r → ∃ pre x post, l = pre ++ x :: post ∧
      r.1.map (·.p.id) = pre.map (·.p.id) ++ f :: post.map (·.p.id)
  | [], r, h => by simp [firstTo] at h
  | o :: os, r, h => by
    simp only [firstTo] at h
    split at h
    · cases h; exact ⟨[], o, os, rfl, by simp⟩
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨pre, x, post, e, ids⟩ := firstTo_ids q z f os r' hr'
      exact ⟨o :: pre, x, post, by simp [e], by simp [ids]⟩

theorem moveFirst_valid (q : GO → Bool) (z : Zone) (g : Game) (h : Valid12 g) : Valid12 (moveFirst q z g) := by
  unfold moveFirst; split
  · exact h
  · rename_i r hr
    obtain ⟨pre, x, post, e, ids⟩ := firstTo_ids q z g.fresh g.objs r hr
    have h1 := h.1; have h2 := h.2
    unfold Valid₁ at h1; unfold Valid₂ at h2
    rw [e] at h1 h2
    constructor
    · intro o ho
      have : o.p.id ∈ r.1.map (·.p.id) := List.mem_map_of_mem ho
      rw [ids] at this
      simp only [List.mem_append, List.mem_cons, List.mem_map] at this
      rcases this with ⟨y, hy, ey⟩ | ey | ⟨y, hy, ey⟩
      · have := h1 y (by simp [hy]); simp; omega
      · simp; omega
      · have := h1 y (by simp [hy]); simp; omega
    · show (r.1.map (·.p.id)).Nodup
      rw [ids]
      simp only [List.map_append, List.map_cons] at h2
      rw [List.nodup_append] at h2 ⊢
      obtain ⟨hpre, hxp, hdis⟩ := h2
      rw [List.nodup_cons] at hxp ⊢
      refine ⟨hpre, ⟨?_, hxp.2⟩, ?_⟩
      · intro hm; simp only [List.mem_map] at hm; obtain ⟨y, hy, ey⟩ := hm
        have := h1 y (by simp [hy]); omega
      · intro a ha b hb; simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp only [List.mem_map] at ha; obtain ⟨y, hy, rfl⟩ := ha
          have := h1 y (by simp [hy]); omega
        · exact hdis a ha b (by simp [hb])

theorem create_valid (g : Game) (p : SB.Perm) (h : Valid12 g) : Valid12 (create g p) := by
  have hf : g.objs.filter (fun x => x.p.id != g.fresh) = g.objs := by
    rw [List.filter_eq_self]; intro o ho; have := h.1 o ho; simp; omega
  have := freshMove g.objs g.fresh g.fresh (tokE g p) (tokE_id g p) h.1 h.2
  rw [hf] at this
  exact this

/-- 601.2a casting moves the card hand -> stack as a new object -/
theorem toStack_valid (g : Game) (o : GO) (h : Valid12 g) (caster : Option Nat := none) :
    Valid12 (toStack g o caster) := by
  have base := freshMove g.objs g.fresh o.p.id (stackCard g o caster) rfl h.1 h.2
  have clock := StickerClock.renewSelected_fresh_le
    (fun x => x.p.id == o.p.id && x.zone == o.zone) .stack g
    { g with
      objs := g.objs.filter (fun x => x.p.id != o.p.id) ++ [stackCard g o caster]
      fresh := g.fresh + 1
      evs := g.evs ++ [.zone o.p.id g.fresh o.zone .stack] }
  exact ⟨fun x hx => Nat.lt_of_lt_of_le (base.1 x hx) clock, base.2⟩

/-- the whole cast action (holder check, timing, payment) keeps the game valid -/
theorem cast_valid (cost sorc mp) (c : CS) (pl i : Nat) (h : Valid12 c.ps.s.g) :
    Valid12 (Gm.cast cost sorc mp c pl i).ps.s.g := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  exact toStack_valid _ _ h (some pl)

/-! ## in-place changes: same ids (and zones), same counter -> still valid -/

end CR.GameValid

import CR.GameValidP3
/-!
# 304.4 / 307.4 (+400.4a): instants and sorceries can't enter the battlefield, on the loop's
effects (R19)

The loop's card moves (`EffI.move`, `EffI.first`: put onto the battlefield, mill, search, ...)
pick only objects with `nbf z`: for the battlefield, no instant or sorcery (`Perm.nonperm`).

* 304.4/307.4  "it remains in its previous zone instead": when every object with id t is an
         instant or sorcery, putting t onto the battlefield changes nothing (move_stays)
* the same for a search/put effect whose candidates are all instants/sorceries (first_stays)
* every object a move/first effect puts onto the battlefield is not an instant or sorcery
         (firstTo_bf: the moved object keeps its card types through 400.7 reborn)
-/
namespace CR.NonpermBf
open CR CR.Gm CR.GameValid

theorem firstTo_none (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO), (∀ o ∈ l, q o = false) → firstTo q z f l = none
  | [], _ => rfl
  | o :: os, h => by
    simp only [firstTo, h o List.mem_cons_self, Bool.false_eq_true, ite_false]
    rw [firstTo_none q z f os (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl

theorem moveFirst_none (q : GO → Bool) (z : Zone) (g : Game) (h : ∀ o ∈ g.objs, q o = false) :
    moveFirst q z g = g := by
  unfold moveFirst; rw [firstTo_none q z g.fresh g.objs h]

/-- 304.4/307.4: an instant or sorcery card told to enter the battlefield stays where it is -/
theorem move_stays (g : Game) (t : Nat) (up : g.down.any (·.1 == g.fresh) = false) (h : ∀ o ∈ g.objs, o.p.id = t → o.p.nonperm = true) :
    (EffI.move t .battlefield).run g = g := by
  simp only [EffI.run, canMoveCardIn_faceUp g _ up, reduceCtorEq, or_self, ite_false]
  rw [moveFirst_none]
  · unfold entZ; simp [StickerClock.renewMoved]
  intro o ho
  by_cases e : o.p.id = t
  · simp [nbfx, nbf, h o ho e]
  · simp [e]

/-- the same for "put a card with property q onto the battlefield" when every candidate is an
instant or sorcery -/
theorem first_stays (g : Game) (q : GO → Bool) (h : ∀ o ∈ g.objs, q o = true → o.p.nonperm = true) :
    (EffI.first q .battlefield).run g = g := by
  simp only [EffI.run, reduceCtorEq, or_self, ite_false]
  rw [moveFirst_none]
  · unfold entZ; simp [StickerClock.renewMoved]
  intro o ho
  cases hq : q o
  · simp [hq]
  · simp [nbfx, nbf, h o ho hq]

/-- the object a battlefield move creates passed `nbf`: it is no instant or sorcery (its card
types survive the 400.7 rebirth) -/
theorem firstTo_bf (q : GO → Bool) (f : Nat) (hq : ∀ o, q o = true → nbf .battlefield o = true) :
    ∀ (l : List GO) (r : List GO × Event), firstTo q .battlefield f l = some r →
      ∀ o ∈ r.1, o ∈ l ∨ o.p.nonperm = false
  | [], _, h, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, o, ho => by
    simp only [firstTo] at h
    split at h
    · rename_i hx; cases h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · have := hq x hx
        simp only [nbf, Bool.not_eq_true', Bool.and_eq_false_iff] at this
        refine .inr ?_
        rcases this with e | e
        · simp at e
        · simpa [SB.Perm.nonperm, SB.Perm.reborn, SB.Perm.clrF, SB.Perm.setF, SB.Perm.printed] using e
      · exact .inl (List.mem_cons_of_mem _ ho)
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact .inl List.mem_cons_self
      · rcases firstTo_bf q f hq xs r' hr' o ho with h1 | h1
        · exact .inl (List.mem_cons_of_mem _ h1)
        · exact .inr h1

/-- 304.4/307.4 on the loop's move effect: every object on the battlefield afterwards was there
before or is no instant or sorcery -/
theorem move_bf (g : Game) (t : Nat) (up : g.down.any (·.1 == g.fresh) = false) (hv : ∀ x ∈ g.objs, x.p.id < g.fresh) :
    ∀ o ∈ ((EffI.move t .battlefield).run g).objs, o ∈ g.objs ∨ o.p.nonperm = false := by
  intro o ho
  simp only [EffI.run, canMoveCardIn_faceUp g _ up, reduceCtorEq, or_self, ite_false] at ho
  obtain ⟨o', ho', e⟩ := entZ_mem _ _ _ o ho
  have key : o' ∈ g.objs ∨ o'.p.nonperm = false := by
    unfold moveFirst at ho'
    split at ho'
    · exact .inl ho'
    · rename_i r hr
      refine firstTo_bf _ g.fresh ?_ g.objs r hr o' ho'
      intro x hx; simp only [nbfx, Bool.and_eq_true] at hx; exact hx.2.1.1
  rcases e with rfl | rfl
  · exact key
  · rcases key with h | h
    · exact .inl (by rw [entFix_old _ o' (by simpa using Nat.ne_of_lt (hv o' h))]; exact h)
    · exact .inr (by unfold entFix; split <;> (try simp only [entO, ↓reduceIte]) <;> exact h)

theorem first_bf (g : Game) (q : GO → Bool) (hv : ∀ x ∈ g.objs, x.p.id < g.fresh) :
    ∀ o ∈ ((EffI.first q .battlefield).run g).objs, o ∈ g.objs ∨ o.p.nonperm = false := by
  intro o ho
  simp only [EffI.run, reduceCtorEq, or_self, ite_false] at ho
  obtain ⟨o', ho', e⟩ := entZ_mem _ _ _ o ho
  have key : o' ∈ g.objs ∨ o'.p.nonperm = false := by
    unfold moveFirst at ho'
    split at ho'
    · exact .inl ho'
    · rename_i r hr
      refine firstTo_bf _ g.fresh ?_ g.objs r hr o' ho'
      intro x hx; simp only [nbfx, Bool.and_eq_true] at hx; exact hx.2.1.1
  rcases e with rfl | rfl
  · exact key
  · rcases key with h | h
    · exact .inl (by rw [entFix_old _ o' (by simpa using Nat.ne_of_lt (hv o' h))]; exact h)
    · exact .inr (by unfold entFix; split <;> (try simp only [entO, ↓reduceIte]) <;> exact h)

end CR.NonpermBf

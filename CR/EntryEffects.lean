import CR.EntryAll
/-!
# 614.12 for the loop's generic "move a card to a zone" effects (R30, GAPS 326 rest)

R30 hub: `EffI.first q z` (search / mill-style "the first card with ...") and `EffI.move t z`
("put card t into zone z") wrap their moveFirst in `entZ z g`: when z is the battlefield, the
object that just entered (id g.fresh) gets the "enters tapped / with +1/+1 counters" replacements
in force (`entFix`, as `mvBf` does since R28). Any other destination is unchanged.
* entZ_enters: the general statement for any query: the new object is the moved one with `entO`
* first_enters / move_enters: the two effects onto the battlefield
* first_new / move_new: 400.7 in the NewObjE form (the same as land play, resolving spells, mvBf)
* first_other / move_other: to another zone nothing but the move happens
-/
namespace CR.EntryEffects
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CardTypes CR.EntryAll

/-- THEOREM (614.12): whatever query moved a card onto the battlefield, the new object is the moved
one with the entry replacements in force applied -/
theorem entZ_enters (q : GO → Bool) (g : Game) (hv : Valid12 g) (y : GO)
    (hy : y ∈ (entZ .battlefield g (moveFirst q .battlefield g)).objs) (hi : y.p.id = g.fresh) :
    ∃ y0 ∈ (moveFirst q .battlefield g).objs, y0.zone = .battlefield ∧ y = { y0 with p := entO (entryChoiceInput g (moveFirst q .battlefield g)) y0 .battlefield y0.p } := by
  have hz : ∀ y0 ∈ (moveFirst q .battlefield g).objs, y0.p.id = g.fresh →
      y0.zone = .battlefield ∧ (moveFirst q .battlefield g).fresh ≠ g.fresh := by
    intro y0 hy0 h0
    unfold moveFirst at hy0 ⊢; split at hy0
    · exact absurd (h0 ▸ hv.1 y0 hy0) (Nat.lt_irrefl _)
    · rename_i r hr
      rcases firstTo_new _ .battlefield g.fresh g.objs r hr y0 hy0 with h1 | h1
      · exact absurd (h0 ▸ hv.1 y0 h1) (Nat.lt_irrefl _)
      · exact ⟨h1.1, by simp⟩
  unfold entZ at hy; split at hy
  · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
    have h0 : y0.p.id = g.fresh := by simpa using hi
    refine ⟨y0, hy0, (hz y0 hy0 h0).1, ?_⟩
    unfold entFix; simp [h0, (hz y0 hy0 h0).1]
  · rename_i hn
    exact absurd ⟨rfl, (hz y hy hi).2⟩ hn

/-- THEOREM (614.12): "put the first card with ... onto the battlefield" -/
theorem first_enters (q : GO → Bool) (g : Game) (hv : Valid12 g) (y : GO)
    (hy : y ∈ ((EffI.first q .battlefield).run g).objs) (hi : y.p.id = g.fresh) :
    ∃ y0 ∈ (moveFirst (fun o => o.zone != .stack && (nbfx .battlefield o && q o)) .battlefield g).objs,
      y0.zone = .battlefield ∧ y = { y0 with p := entO (entryChoiceInput g (moveFirst (fun o => o.zone != .stack && (nbfx .battlefield o && q o)) .battlefield g)) y0 .battlefield y0.p } := by
  simp only [EffI.run] at hy
  rw [if_neg (by simp)] at hy
  exact entZ_enters _ g hv y hy hi

/-- THEOREM (614.12): "put card t onto the battlefield" -/
theorem move_enters (t : Nat) (g : Game) (hv : Valid12 g) (y : GO)
    (hy : y ∈ ((EffI.move t .battlefield).run g).objs) (hi : y.p.id = g.fresh) :
    ∃ y0 ∈ (moveFirst (fun o => o.zone != .stack && (nbfx .battlefield o && o.p.id == t)) .battlefield g).objs,
      y0.zone = .battlefield ∧ y = { y0 with p := entO (entryChoiceInput g (moveFirst (fun o => o.zone != .stack && (nbfx .battlefield o && o.p.id == t)) .battlefield g)) y0 .battlefield y0.p } := by
  simp only [EffI.run, canMoveCard_other .battlefield _ (by decide)] at hy
  rw [if_neg (by simp)] at hy
  exact entZ_enters _ g hv y hy hi

/-- 400.7 + 614.12 for any query -/
theorem entZ_new (q : GO → Bool) (g : Game) (hv : Valid12 g) (y : GO)
    (hy : y ∈ (entZ .battlefield g (moveFirst q .battlefield g)).objs) (hi : y.p.id = g.fresh) : NewObjE y.p := by
  obtain ⟨y0, hy0, e⟩ := entZ_mem _ _ _ y hy
  rcases e with e | e <;> subst e
  · exact newE_of_new _ (new_moveFirst _ _ g hv _ hy0 hi)
  · exact entFix_newE _ y0 (new_moveFirst _ _ g hv _ hy0 (by simpa using hi))

/-- THEOREM (400.7): the card an effect puts onto the battlefield is a new object (NewObjE form) -/
theorem first_new (q : GO → Bool) (g : Game) (hv : Valid12 g) (y : GO)
    (hy : y ∈ ((EffI.first q .battlefield).run g).objs) (hi : y.p.id = g.fresh) : NewObjE y.p := by
  simp only [EffI.run] at hy; rw [if_neg (by simp)] at hy
  exact entZ_new _ g hv y hy hi

theorem move_new (t : Nat) (g : Game) (hv : Valid12 g) (y : GO)
    (hy : y ∈ ((EffI.move t .battlefield).run g).objs) (hi : y.p.id = g.fresh) : NewObjE y.p := by
  simp only [EffI.run] at hy; rw [if_neg (by simp)] at hy
  exact entZ_new _ g hv y hy hi

/-- to any other zone (hand, graveyard, library, exile, command) the effect is the plain move -/
theorem first_other (q : GO → Bool) (z : Zone) (g : Game) (hz : z ≠ .battlefield) (hs : z ≠ .stack) (ho : z ≠ .outside) :
    let query := fun o : GO => o.zone != .stack && (nbfx z o && q o)
    (EffI.first q z).run g = StickerClock.renewSelected query z g (moveFirst query z g) := by
  simp only [EffI.run]; rw [if_neg (fun h => h.elim hs ho), entZ_other _ _ _ hz]

theorem move_other (t : Nat) (z : Zone) (g : Game) (hz : z ≠ .battlefield) (hs : z ≠ .stack) (ho : z ≠ .outside) :
    (EffI.move t z).run g = StickerClock.renewMoved g
      (moveFirst (fun o => o.zone != .stack && (canMoveCard z o && o.p.id == t)) z g) := by
  simp only [EffI.run]; rw [if_neg (fun h => h.elim hs ho), entZ_other _ _ _ hz]

end CR.EntryEffects

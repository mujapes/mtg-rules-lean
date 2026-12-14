import CR.Sticker
import CR.CovW4_K34
/-!
# W4 K37 Stickers (CR/Sticker on the layer stores) and Attractions (CR/CZDeck: the Attraction deck, the
roll to visit in the variant turn-based action, visit triggers in Game.gT)
-/
namespace CR.CovW4_K37
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Sticker CR.CZDeck

/-! ## stickers -/

/-- THEOREM (123.3b): a player can't put a sticker on an object they don't own: that part does nothing -/
theorem put_not_owner (pl s i : Nat) (g : Game) (h : ownerOf g i ≠ some pl) : put pl s i g = g := by
  have : canPut g pl s i = false := by
    simp only [canPut, Bool.and_eq_false_iff]; left; left; left; simpa using h
  simp [put, this]

/-- THEOREM (123.3, 123.2c): only a sticker the player has access to (on a chosen sheet), and only one not
already on an object, can be put on -/
theorem put_needs_access (pl s i : Nat) (g : Game) (h : acc g pl s = none) : put pl s i g = g := by
  have : canPut g pl s i = false := by simp [canPut, h]
  simp [put, this]

theorem put_needs_free (pl s i : Nat) (g : Game) (j : Int) (hj : onObj g pl s = some j)
    (h0 : 0 ≤ j) (owner : ownerOf g j.toNat = some pl) : put pl s i g = g := by
  have legal : canPut g pl s i = false := by
    simp [canPut, hj, h0, owner]
  simp [put, legal]

/-- THEOREM (123.3c, 107.17): a sticker with a ticket cost can't be put on unless the owner has that many
ticket counters; when it is, exactly that many ticket counters are removed -/
theorem put_needs_tickets (pl s i : Nat) (g : Game) (h : g.pctr pl PK.ticket < cost g pl s) : put pl s i g = g := by
  have : canPut g pl s i = false := by
    simp only [canPut, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]; right; exact h
  simp [put, this]

theorem put_pays (pl s i : Nat) (g : Game) (h : canPut g pl s i = true) :
    (put pl s i g).pctr pl PK.ticket = g.pctr pl PK.ticket - cost g pl s := by
  simp [put, h, place]

/-- THEOREM (123.3, 123.4, 613.7k, 123.1): once put on, the sticker is on that object (the object is
stickered), with a new timestamp (the game's next object number); it is a record, not an object: no object
is added or changed -/
theorem put_on (pl s i : Nat) (g : Game) (h : canPut g pl s i = true) :
    row g pl s i ∈ (put pl s i g).ext sTag ∧ stickered (put pl s i g) i = true ∧
    (row g pl s i).getD 4 0 = (g.fresh : Int) ∧ (put pl s i g).objs = g.objs := by
  have hm := (put_timestamp pl s i g h).1
  refine ⟨hm, List.any_eq_true.mpr ⟨_, hm, by simp⟩, rfl, (put_book pl s i g).1⟩

/-- 123.8: a placed power and toughness sticker contributes a 7b effect
to its current object's layer calculation. -/
theorem pt_sticker (pl s i : Nat) (g : Game) (h : canPut g pl s i = true)
    (hk : kindOf g pl s = 2) :
    ∃ pos, {
      obj := i
      eff := LayerStore.effOf 0 (aOf g pl s) (bOf g pl s) g.fresh pos
      dur := .forever } ∈ LayerStore.dsSticker (put pl s i g) := by
  have mem := (put_timestamp pl s i g h).1
  obtain ⟨pos, indexed⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨pos, List.mem_filterMap.mpr ⟨(row g pl s i, pos),
    List.mk_mem_zipIdx_iff_getElem?.mpr indexed, ?_⟩⟩
  simp [LayerStore.stickerEffect, StickerTrace.holder, row, hk]

/-- 123.7: a keyword ability sticker contributes a layer-6 effect to its holder. -/
theorem ability_sticker (pl s i : Nat) (g : Game) (h : canPut g pl s i = true)
    (hk : kindOf g pl s = 1) (keyword : 0 ≤ bOf g pl s) (o : GO) (target : o.p.id = i) :
    kwN ⟨.ability, g.fresh, 0, 0, fun x => x ||| 2 ^ (aOf g pl s).toNat⟩ ∈
      kwEffsOf (put pl s i g) o := by
  apply List.mem_map.mpr
  refine ⟨_, List.mem_append_left _ (List.mem_append_right _ ?_), rfl⟩
  apply List.mem_filterMap.mpr
  refine ⟨row g pl s i, (put_timestamp pl s i g h).1, ?_⟩
  simp [stickerKeywordEffects, StickerTrace.holder, row, hk, keyword, target]

/-- THEOREM (123.4): an object without a sticker on it is not stickered -/
theorem not_stickered (g : Game) (i : Nat) (h : ∀ r ∈ g.ext sTag, holder g r ≠ (i : Int)) : stickered g i = false := by
  simp only [stickered, List.any_eq_false, beq_iff_eq]; exact h

/-! ## Attractions -/

/-- 701.51b: open an Attraction: the top card of pl's Attraction deck leaves the deck record and the
face-down record, then moves onto the battlefield (the loop's move effect, 400.7) -/
def popAttr (pl : Nat) (g : Game) : Game :=
  match deck g kAttr pl with
  | [] => g
  | i :: r => { g with ext := setL deckTag kAttr pl r g.ext, down := g.down.filter (·.1 != i) }

theorem popAttr_book (pl : Nat) : BookOnly (popAttr pl) := by
  intro g; unfold popAttr; split <;> simp

def openE (pl : Nat) : EffI :=
  .look (fun g => (deck g kAttr pl).headD 0) (fun i => .seq (.book (popAttr pl) (popAttr_book pl)) (.move i .battlefield))

/-- THEOREM (701.51b, 718.3, 701.51a): opening an Attraction takes the top card of the player's Attraction
deck off the deck, face up, and moves it onto the battlefield -/
theorem open_spec (pl i : Nat) (r : List Nat) (g : Game) (h : deck g kAttr pl = i :: r) :
    (openE pl).run g = (EffI.move i .battlefield).run (popAttr pl g) ∧ deck (popAttr pl g) kAttr pl = r ∧
    (popAttr pl g).down.any (·.1 == i) = false := by
  refine ⟨by simp [openE, EffI.run, h], ?_, ?_⟩
  · show getL deckTag kAttr pl (popAttr pl g).ext = r
    unfold popAttr; rw [h]; exact getL_setL _ _ _ _ _
  · unfold popAttr; rw [h]; simp [List.any_filter]

/-- THEOREM (505.5, 718.4, 703.4g): at the beginning of the precombat main phase a player who controls an
Attraction rolls to visit (a six-sided die roll of kind 1, logged; no stack) as the variant turn-based
action -/
theorem visit_roll (pl : Nat) (g : Game) (ha : archenemy g pl = false) (hA : hasAttr g pl = true) :
    tbaF pl g = { g with evs := g.evs ++ [Event.roll pl 6 (g.dieO g.nRand 6) 1], nRand := g.nRand + 1 } := by
  simp [tbaF, ha, hA, rollVisitG]

/-- THEOREM (718.5, 702.159a, 718.1): a visit ability triggers when its controller rolls to visit and the
result is one of the Attraction's lit numbers -/
theorem visit_fires (g : Game) (j : Nat) (ht : g.gT[j]? = some visitRow) (pl r : Nat) (o : GO) (ho : o ∈ g.objs)
    (hz : o.zone = .battlefield) (hc : o.p.ctrl = pl) (hs : o.p.subs.contains Sub.attraction = true) (hl : lit g.view o r = true) :
    (⟨pl, (o.p.id, gtKey j pl o.p.id)⟩ : Waiting (Nat × Nat)) ∈ gtFires g (Event.roll pl 6 r 1) := by
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨j, visitRow, ht, (pl, o.p.id), ?_, rfl⟩
  simp only [visitRow, ite_true, List.mem_map, List.mem_filter]
  exact ⟨o, ⟨by simpa [Game.view] using ho, by simp [hz, hc, List.contains_iff_mem.mp hs, hl]⟩, rfl⟩

/-- THEOREM (718.5): an unlit result triggers nothing for that Attraction -/
theorem visit_unlit (g : Game) (pl r : Nat) (o : GO) (hl : lit g.view o r = false) :
    (pl, o.p.id) ∉ visitRow g.view (Event.roll pl 6 r 1) ∨ ∃ o' ∈ g.objs, o'.p.id = o.p.id ∧ o' ≠ o := by
  by_cases hx : ∃ o' ∈ g.objs, o'.p.id = o.p.id ∧ o' ≠ o
  · exact Or.inr hx
  · left
    intro h
    simp only [visitRow, ite_true, List.mem_map, List.mem_filter] at h
    obtain ⟨o', ⟨ho', hf⟩, he⟩ := h
    have hid := (Prod.mk.inj he).2
    have heq : o' = o := Classical.byContradiction fun hn =>
      hx ⟨o', by simpa [Game.view] using ho', hid, hn⟩
    subst o'
    simp [hl] at hf

end CR.CovW4_K37

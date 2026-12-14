import CR.GameCards
import CR.GameSpell
import CR.GameCast
import CR.GameMove
/-!
# Section 4 zones on the real Game's zone moves (R21)

The Game's four zone-move operations (Gm.moveTo: resolution/finishing spells, Gm.moveBf: from the
battlefield, Gm.moveFirst: from libraries, hands, graveyards, exile, Gm.toStack: casting) all make
a NEW object with the next id and one zone event. Proved here for all states:
* 400.7 / 403.4  the moved object gets a new id (Game.fresh), its status is reset (Perm.reborn)
                 and no object keeps the old id (no relationship to the old object)
* 404.1          what moves to a graveyard is in its OWNER's graveyard (holderOf = owner)
* 406.2          exiled objects are in their owner's exile zone (holderOf = owner)
* 406.7          an object in exile that "becomes exiled" doesn't change zones (event exile -> exile)
                 but becomes a new object with the next id
* 405.1          a cast card is put on the stack as a new object controlled by the caster's holder
-/
namespace CR.Zones4
open CR CR.Gm

/-- 400.7: moveTo leaves no object with the old id but the new one, which has the next id -/
theorem moveTo_old_gone (g : Game) (o : GO) (z : Zone) (x : GO) (hx : x ∈ (moveTo g o z).objs)
    (hi : x.p.id = o.p.id) : x.p.id = g.fresh := by
  simp only [moveTo, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨_, h⟩ | rfl
  · simp [hi] at h
  · simp

/-- 400.7/403.4: the new object is in zone z with the next id, a fresh status, and one zone event -/
theorem moveTo_new (g : Game) (o : GO) (z : Zone) :
    { o with zone := z, p := ({ o.p with id := g.fresh, ctrl := zctl o z, ts := g.fresh }).reborn } ∈ (moveTo g o z).objs ∧
    (moveTo g o z).fresh = g.fresh + 1 ∧ (moveTo g o z).evs = g.evs ++ [.zone o.p.id g.fresh o.zone z] := by
  simp [moveTo]

/-- 404.1 / 406.2: a card put into a graveyard or exile is in its owner's zone -/
theorem gy_owner (o : GO) (p : SB.Perm) : holderOf { o with zone := .graveyard, p := p } = o.owner := rfl
theorem exile_owner (o : GO) (p : SB.Perm) : holderOf { o with zone := .exile, p := p } = o.owner := rfl

/-- 404.1/406.2: the controller recorded for a card moved to a graveyard or exile is its owner -/
theorem to_gy_ctrl (o : GO) : zctl o .graveyard = o.owner ∧ zctl o .exile = o.owner := ⟨rfl, rfl⟩

/-- 400.7: moveBf from the battlefield: the event names the old id and the new id g.fresh -/
theorem moveBf_event (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    (moveBf g t z).evs = g.evs ++ [.zone t g.fresh .battlefield z] ∧ (moveBf g t z).fresh = g.fresh + 1 := by
  simp [moveBf, hf]

/-- firstTo's event names the moved object, the new id and both zones -/
theorem firstTo_event (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO) r, firstTo q z f l = some r → ∃ o ∈ l, q o = true ∧ r.2 = .zone o.p.id f o.zone z
  | [], _, h => by simp [firstTo] at h
  | o :: os, r, h => by
    unfold firstTo at h
    split at h
    · rename_i hq; cases h; exact ⟨o, List.mem_cons_self .., hq, rfl⟩
    · cases hd : firstTo q z f os with
      | none => rw [hd] at h; cases h
      | some r' =>
        rw [hd] at h; cases h
        obtain ⟨o', ho', hq', he⟩ := firstTo_event q z f os r' hd
        exact ⟨o', List.mem_cons_of_mem _ ho', hq', he⟩

/-- 406.7: exiling an object that is already in exile (every object the instruction selects is in
exile) is a move from exile to exile: no zone change, but the event names a NEW object (next id) -/
theorem exile_again (q : GO → Bool) (g : Game) (hq : ∀ o ∈ g.objs, q o = true → o.zone = .exile)
    (h : (firstTo q .exile g.fresh g.objs).isSome) :
    ∃ i, (moveFirst q .exile g).evs = g.evs ++ [.zone i g.fresh .exile .exile] ∧
      (moveFirst q .exile g).fresh = g.fresh + 1 := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨o, ho, hqo, he⟩ := firstTo_event q .exile g.fresh g.objs r hr
  refine ⟨o.p.id, ?_, ?_⟩
  · simp only [moveFirst, hr, finishFirstMove_evs, he, hq o ho hqo]
  · simp only [moveFirst, hr, finishFirstMove_fresh]

/-- 405.1: casting puts the card on the stack as a new object (next id) controlled by the player
whose zone it was cast from, with one zone event -/
theorem toStack_new (g : Game) (o : GO) :
    { o with zone := .stack, p := ({ o.p with id := g.fresh, ts := g.fresh, ctrl := holderOf o }).reborn } ∈ (toStack g o).objs ∧
    (toStack g o).evs = g.evs ++ [.zone o.p.id g.fresh o.zone .stack] := by
  simp [toStack, stackCard]

/-- 400.7: casting leaves no object with the card's old id but the new spell -/
theorem toStack_old_gone (g : Game) (o : GO) (x : GO) (hx : x ∈ (toStack g o).objs)
    (hi : x.p.id = o.p.id) : x.p.id = g.fresh := by
  simp only [toStack, stackMove_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨_, h⟩ | rfl
  · simp [hi] at h
  · simp [stackCard]

end CR.Zones4

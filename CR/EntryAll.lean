import CR.CardTypesP2
/-!
# 614.12 on every battlefield entry path of the loop (R28, GAPS 326 rest)

R27 applied the "enters tapped / enters with +1/+1 counters" replacement effects in force
(`Game.entT`, `Game.entP1`, inputs of the game: every theorem holds for every value) to a land played
and a resolving permanent spell. R28 adds the other two ways onto the battlefield:
* an effect putting a card onto the battlefield (`Gm.mvBf`, used by `putOnto`): the moved object is
  fixed by `entFix` (only tapped / +1/+1 counters change: mvBf_idz, entFix_* simp lemmas)
* token creation (`Gm.create`, 111.1/701.7a): the token enters as `tokE` (create_enters)
* 400.7: the object an effect puts onto the battlefield is new apart from the entry effects
  (new_mvBf: NewObjE, the same form as land play and resolving spells, so `new_object_entry` states
  400.7 for all four entry paths at once)
-/
namespace CR.EntryAll
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CardTypes

theorem newE_of_new (p : SB.Perm) (h : NewObj p) : NewObjE p := by
  obtain ⟨a, b, c, d, e, f, k, l, m, n, q⟩ := h
  exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, by simp [q, stripRoomDesignations]⟩

theorem entFix_newE (g : Game) (y : GO) (h : NewObj y.p) : NewObjE (entFix g y).p := by
  unfold entFix; split
  · exact entO_newE g y .battlefield y.p h
  · exact newE_of_new _ h

/-- THEOREM (400.7 + 614.12): the object an effect puts onto the battlefield (id = the object counter)
is new apart from what the entry replacement effects gave it -/
theorem new_mvBf (g : Game) (t : Nat) (hv : Valid12 g) (y : GO) (hy : y ∈ (mvBf g t).objs)
    (hi : y.p.id = g.fresh) : NewObjE y.p := by
  obtain ⟨y0, hy0, e⟩ := mvBf_mem g t y hy
  rcases e with e | e <;> subst e
  · exact newE_of_new _ (new_moveFirst _ _ g hv _ hy0 hi)
  · exact entFix_newE _ y0 (new_moveFirst _ _ g hv _ hy0 (by simpa using hi))

/-- the object firstTo moves is in zone z with id f -/
theorem firstTo_new (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event),
    firstTo q z f l = some r → ∀ y ∈ r.1, y ∈ l ∨ (y.zone = z ∧ y.p.id = f)
  | [], _, h, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, y, hy => by
    simp only [firstTo] at h
    split at h
    · cases h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hy)
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl List.mem_cons_self
      · rcases firstTo_new q z f xs r' hr' y hy with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h1

private theorem firstTo_places_selected (q : GO → Bool) (z : Zone) (fresh : Nat) (o : GO)
    (objects : List GO) (found : objects.find? q = some o) :
    ∃ result, firstTo q z fresh objects = some result ∧
      { o with
        zone := z, p := ({ o.p with id := fresh, ctrl := zctl o z, ts := fresh }).reborn } ∈ result.1 := by
  induction objects with
  | nil => simp at found
  | cons first rest ih =>
    by_cases chosen : q first = true
    · have equal : first = o := by simpa [List.find?_cons, chosen] using found
      subst first
      let moved : GO := { o with
        zone := z, p := ({ o.p with id := fresh, ctrl := zctl o z, ts := fresh }).reborn }
      exact ⟨(moved :: rest, .zone o.p.id fresh o.zone z),
        by simp [firstTo, chosen, moved], List.mem_cons_self⟩
    · have tail : rest.find? q = some o := by simpa [List.find?_cons, chosen] using found
      obtain ⟨result, returned, member⟩ := ih tail
      exact ⟨(first :: result.1, result.2), by simp [firstTo, chosen, returned],
        List.mem_cons_of_mem _ member⟩

/-- 712.11: the ordinary effect move of a card showing its front
face puts that face onto the battlefield under its new identity. -/
theorem move_card_keeps_front (g : Game) (card : Nat) (o : GO) (front : SB.Perm)
    (found : g.objs.find? (fun x => x.zone != .stack &&
      (canMoveCardIn g .battlefield x && x.p.id == card)) = some o)
    (normal : o.nrm = some front) (frontUp : o.p.name = front.name) :
    ∃ permanent ∈ ((EffI.move card .battlefield).run g).objs,
      permanent.zone = .battlefield ∧ permanent.p.id = g.fresh ∧
      permanent.nrm = some front ∧ permanent.altUp = false := by
  let raw := moveFirst (fun x => x.zone != .stack &&
    (canMoveCardIn g .battlefield x && x.p.id == card)) .battlefield g
  let entrant : GO := { o with
    zone := .battlefield, p := ({ o.p with id := g.fresh, ctrl := zctl o .battlefield, ts := g.fresh }).reborn }
  obtain ⟨moved, step, foundEntrant⟩ := firstTo_places_selected _ .battlefield g.fresh o g.objs found
  have member : entrant ∈ raw.objs := by simpa [raw, moveFirst, step, entrant] using foundEntrant
  have frontProfile : entrant.altUp = false := by simp [entrant, GO.altUp, normal, frontUp]
  let entered := entZ .battlefield g raw
  have records : ((EffI.move card .battlefield).run g).objs = entered.objs := by
    have moved := show (StickerClock.renewMoved g entered).objs = entered.objs by
      unfold StickerClock.renewMoved
      split <;> rfl
    simpa only [EffI.run, show ¬ ((.battlefield : Zone) = .stack ∨ (.battlefield : Zone) = .outside) by decide,
      ite_false, raw, entered] using moved
  rw [records]
  rcases entZ_cases .battlefield g raw with same | applied
  · refine ⟨entrant, ?_, rfl, rfl, normal, frontProfile⟩
    change entrant ∈ (entZ .battlefield g raw).objs
    rwa [same]
  · let permanent := entFix (entryChoiceInput g raw) entrant
    refine ⟨permanent, ?_, by simp [permanent, entrant], by simp [permanent, entrant], ?_, ?_⟩
    · change permanent ∈ (entZ .battlefield g raw).objs
      rw [applied, entFixGame_objs]
      exact List.mem_map_of_mem member
    · unfold permanent entFix; split <;> exact normal
    · unfold permanent entFix; split
      · simp [GO.altUp, entO, entrant, normal, frontUp]
      · exact frontProfile

/-- THEOREM (614.12, 701.?/608.2 "put onto the battlefield"): the permanent an effect puts onto the
battlefield enters tapped / with +1/+1 counters exactly as the replacement effects in force say for
it: it is the moved object y0 with `entO` applied, nothing else changed -/
theorem mvBf_enters (g : Game) (t : Nat) (hv : Valid12 g) (y : GO) (hy : y ∈ (mvBf g t).objs)
    (hi : y.p.id = g.fresh) :
    ∃ y0 ∈ (mvBf0 g t).objs, y0.zone = .battlefield ∧ y = { y0 with p := entO (entryChoiceInput g (mvBf0 g t)) y0 .battlefield y0.p } := by
  have hz : ∀ y0 ∈ (mvBf0 g t).objs, y0.p.id = g.fresh → y0.zone = .battlefield ∧ (mvBf0 g t).fresh ≠ g.fresh := by
    intro y0 hy0 h0
    unfold mvBf0 moveFirst at hy0 ⊢; split at hy0
    · exact absurd (h0 ▸ hv.1 y0 hy0) (Nat.lt_irrefl _)
    · rename_i r hr
      rcases firstTo_new _ .battlefield g.fresh g.objs r hr y0 hy0 with h1 | h1
      · exact absurd (h0 ▸ hv.1 y0 h1) (Nat.lt_irrefl _)
      · exact ⟨h1.1, by simp⟩
  unfold mvBf at hy; split at hy
  · exact absurd ‹_› (hz y hy hi).2
  · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
    have h0 : y0.p.id = g.fresh := by simpa using hi
    refine ⟨y0, hy0, (hz y0 hy0 h0).1, ?_⟩
    unfold entFix; simp [h0, (hz y0 hy0 h0).1]

/-- THEOREM (111.1, 701.7a, 614.12): a created token enters as a new object (the next id) tapped
exactly when its profile is tapped or an "enters tapped" effect applies to it, with the +1/+1
counters of its profile plus those the effects in force give it; one `created` event, no tap or
counter event -/
theorem create_enters (g : Game) (p : SB.Perm) :
    ∃ n ∈ (create g p).objs, n.p.id = g.fresh ∧ n.zone = .battlefield ∧ n.token = true ∧
      n.p.tapped = (p.tapped || g.entT (tokO g p) || (tokenEntryMods g (tokO g p)).1) ∧
      n.p.plus = p.plus + g.entP1 (tokO g p) + (tokenEntryMods g (tokO g p)).2 ∧
      (create g p).evs = g.evs ++ [.created g.fresh] := by
  refine ⟨tokE g p, (create_new g p).2.2, by simp, rfl, rfl, ?_, ?_, (create_new g p).2.1⟩ <;>
    rw [tokE_p] <;> simp [tokO, SB.Perm.setF]

/-- 614.1c: no entry effect in force for the token: it enters exactly as created -/
theorem create_plain (g : Game) (p : SB.Perm) (h1 : g.entT (tokO g p) = false) (h2 : g.entP1 (tokO g p) = 0)
    (lore : EntR.loreAdd g.ext (tokO g p) (tokO g p).p.kwp = 0)
    (noLayeredMods : tokenEntryMods g (tokO g p) = (false, 0)) :
    (create g p).objs = g.objs ++ [tokO g p] := by
  simp [create, tokE_plain g p h1 h2 lore noLayeredMods]

/-- THEOREM (400.7 with 614.12, one form for every way onto the battlefield): the new object
(numbered by the object counter) made by a land play, a resolving permanent spell, or an effect
putting a card onto the battlefield is new apart from the entry replacement effects (NewObjE) -/
theorem new_object_entry (g : Game) (hv : Valid12 g) (y : GO) (hi : y.p.id = g.fresh) :
    (∀ t z, y ∈ (moveStackObj g t z).objs → NewObjE y.p) ∧
    (∀ o, y ∈ (Gm.toBf g o).objs → NewObjE y.p) ∧
    (∀ t, y ∈ (mvBf g t).objs → NewObjE y.p) :=
  ⟨fun t z h => new_moveStackObj g t z hv y h hi, fun o h => new_toBf g o hv y h hi,
   fun t h => new_mvBf g t hv y h hi⟩

end CR.EntryAll

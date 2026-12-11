import CR.CovW1_K07
import CR.GameValidP3
/-!
# W1 K10: searching a library for a quantity of cards (701.23d) on the machine

The effect language's search-to-zone is `EffI.first q z` (the first card with q in the object list,
i.e. the first one found, moved to zone z as a new object, 400.7). 701.23d: searching simply for a
quantity ("a card") must find one if the zone has any: whenever pl's library holds a card that may go to
z, the search moves one (a new object in z). Quantified over every game, player and zone.
-/
namespace CR.CovW1_K10
open CR CR.Gm CR.GameValid

theorem firstTo_some (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO), (∃ x ∈ l, q x = true) → ∃ r, firstTo q z f l = some r
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | o :: os, ⟨x, hx, hq⟩ => by
    unfold firstTo; split
    · exact ⟨_, rfl⟩
    · rename_i hn
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hq hn
      · obtain ⟨r, hr⟩ := firstTo_some q z f os ⟨x, hx, hq⟩
        exact ⟨_, by rw [hr]; rfl⟩

/-- THEOREM (701.23d): "search your library for a card and put it into z": if pl's library has a card
that can go to z (not a spell on the stack; 400.4a), one card is found: a new object with the next id
is in z afterwards -/
theorem search_finds (pl : Nat) (z : Zone) (g : Game) (hz : ¬ (z = .stack ∨ z = .outside))
    (h : ∃ x ∈ g.objs, (x.zone != .stack && (nbfx z x && isZ .library pl x)) = true) :
    ∃ y ∈ ((EffI.first (isZ .library pl) z).run g).objs, y.p.id = g.fresh ∧ y.zone = z := by
  obtain ⟨r, hr⟩ := firstTo_some _ z g.fresh g.objs h
  obtain ⟨y, hy, h1, h2, -⟩ := CR.CovW1_K07.firstTo_stamp _ z g.fresh g.objs r hr
  have hm : moveFirst (fun o => o.zone != .stack && (nbfx z o && isZ .library pl o)) z g =
      { g with objs := r.1, fresh := g.fresh + 1, evs := g.evs ++ [r.2] } := by
    unfold moveFirst; rw [hr]
  simp only [EffI.run, if_neg hz]
  rw [hm]
  rcases entZ_cases z g { g with objs := r.1, fresh := g.fresh + 1, evs := g.evs ++ [r.2] } with e | e <;> rw [e]
  · exact ⟨y, hy, h1, h2⟩
  · exact ⟨entFix g y, List.mem_map_of_mem hy, by simp [h1], by simp [h2]⟩

end CR.CovW1_K10

import CR.GameValidAllP4
/-!
# 601.8 on the loop's cast records (R34)

601.8: "Casting a spell that alters costs won't affect spells and abilities that are already on the
stack." The loop records, as a cast goes through (castMark in fdIn), the total mana spent (Game.spent),
the additional costs paid (Game.addp) and the alternative cost chosen (Game.altp) under the new
spell's id g.fresh. Those records are what later rules read ("if it was kicked", increment, ...).
Here: a new cast only adds its own records in front; the records of every spell cast earlier (any
other id) are read back unchanged, whatever the new spell's costs.
-/
namespace CR.CostsFixed
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem fdMark_recs (R : Rules) (nm : Nat) (g : Game) :
    (fdMark R nm g).spent = g.spent ∧ (fdMark R nm g).addp = g.addp ∧ (fdMark R nm g).altp = g.altp := by
  unfold fdMark; split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem altMark_recs (alt : Option Nat) (g : Game) :
    (altMark alt g).spent = g.spent ∧ (altMark alt g).addp = g.addp ∧ (altMark alt g).fresh = g.fresh ∧
    (∃ l, (altMark alt g).altp = l ++ g.altp ∧ ∀ e ∈ l, e.1 = g.fresh) := by
  cases alt with
  | none => exact ⟨rfl, rfl, rfl, [], rfl, by simp⟩
  | some j => exact ⟨rfl, rfl, rfl, [(g.fresh, j)], rfl, by simp⟩

theorem fdMark_fresh (R : Rules) (nm : Nat) (g : Game) : (fdMark R nm g).fresh = g.fresh := by
  unfold fdMark; split
  · split <;> rfl
  · rfl

/-- THEOREM (601.8, 601.2h): the cast's records: the mana spent and the additional costs of the new
spell (id g.fresh) go in front of the earlier records, which are kept as they were -/
theorem castMark_recs (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat) (ad : List Nat) :
    (castMark R fd alt nm g sp ad).spent = (g.fresh, sp) :: g.spent ∧
    (castMark R fd alt nm g sp ad).addp = (g.fresh, ad) :: g.addp := by
  have h1 : (if fd then fdMark R nm g else g).spent = g.spent ∧ (if fd then fdMark R nm g else g).addp = g.addp ∧
      (if fd then fdMark R nm g else g).fresh = g.fresh := by
    split
    · exact ⟨(fdMark_recs R nm g).1, (fdMark_recs R nm g).2.1, fdMark_fresh R nm g⟩
    · exact ⟨rfl, rfl, rfl⟩
  have h2 := altMark_recs alt (if fd then fdMark R nm g else g)
  unfold castMark cxMark adMark spMark
  simp only [gyMark, h2.1, h2.2.1, h2.2.2.1, h1.1, h1.2.1, h1.2.2]
  exact ⟨trivial, trivial⟩

/-- THEOREM (601.8): for any spell already cast (an id other than the new one), the mana spent on it
and the additional costs paid for it read the same after a new cast -/
theorem earlier_unchanged (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat) (ad : List Nat)
    (i : Nat) (hi : i ≠ g.fresh) :
    (castMark R fd alt nm g sp ad).spent.lookup i = g.spent.lookup i ∧
    (castMark R fd alt nm g sp ad).addp.lookup i = g.addp.lookup i := by
  obtain ⟨e1, e2⟩ := castMark_recs R fd alt nm g sp ad
  rw [e1, e2]
  have : (i == g.fresh) = false := by simpa using hi
  simp [List.lookup, this]

/-- R36: the alternative-cost records after the cast are those of its inner marks (cxMark touches only ext) -/
theorem castMark_altp (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat) (ad : List Nat) :
    (castMark R fd alt nm g sp ad).altp = (altMark alt (gyMark none (if fd then fdMark R nm g else g))).altp := by
  unfold castMark cxMark adMark spMark; rfl

/-- THEOREM (601.8): the alternative cost chosen for an earlier spell reads the same after a new cast -/
theorem earlier_alt_unchanged (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat) (ad : List Nat)
    (i : Nat) (hi : i ≠ g.fresh) :
    (castMark R fd alt nm g sp ad).altp.lookup i = g.altp.lookup i := by
  have h1 : (gyMark none (if fd then fdMark R nm g else g)).altp = g.altp ∧ (gyMark none (if fd then fdMark R nm g else g)).fresh = g.fresh := by
    show (if fd then fdMark R nm g else g).altp = g.altp ∧ (if fd then fdMark R nm g else g).fresh = g.fresh
    split
    · exact ⟨(fdMark_recs R nm g).2.2, fdMark_fresh R nm g⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨_, _, _, l, hl, hf⟩ := altMark_recs alt (gyMark none (if fd then fdMark R nm g else g))
  rw [castMark_altp]
  rw [hl, h1.1]
  rw [h1.2] at hf; clear hl
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := hf e (List.mem_cons_self ..)
    have : (i == e.1) = false := by rw [he]; simpa using hi
    simp only [List.cons_append, List.lookup, this]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))

end CR.CostsFixed

import CR.GameValidP3
/-!
# W1b K10: searching (701.23c, 701.23e, 701.23j) and cards brought in from outside the game (108.3b, 400.11b)

The effect language's search is `EffI.first q z` and bringing a card in from outside the game is
`EffI.fromOut pl q z` (bringOut: pickOut finds a card pl OWNS outside the game). Quantified over every
game, player, zone and quality.
-/
namespace CR.CovW1b_K10
open CR CR.Gm CR.GameValid

theorem firstTo_none (z : Zone) (f : Nat) : ∀ l : List GO, firstTo (fun _ => false) z f l = none
  | [] => rfl
  | o :: os => by simp [firstTo, firstTo_none z f os]

/-- 701.23c: a search for cards with a quality nothing can have (undefined: the always-false quality)
finds nothing: the game is unchanged -/
theorem search_undefined (z : Zone) (g : Game) : (EffI.first (fun _ => false) z).run g = g := by
  simp only [EffI.run]
  split
  · rfl
  · have : (fun o : GO => o.zone != .stack && (nbfx z o && false)) = (fun _ => false) := by funext o; simp
    simp only [this, moveFirst, firstTo_none]
    unfold entZ; simp

/-- 701.23e: a search that does not say to reveal reveals nothing: the reveal record (Game.rvl) is unchanged -/
theorem search_no_reveal (q : GO → Bool) (z : Zone) (g : Game) : ((EffI.first q z).run g).rvl = g.rvl := by
  simp only [EffI.run]
  split
  · rfl
  · rcases entZ_cases z g (moveFirst (fun o => o.zone != .stack && (nbfx z o && q o)) z g) with e | e <;> rw [e] <;>
      (unfold moveFirst; split <;> rfl)

/-- SCHEMA 701.23j / 108.3b / 400.11b: a card brought in from outside the game is one pl owns there; it
becomes a new object in the zone, owned by pl, and is no longer outside the game (it stays in the game) -/
theorem from_outside (pl : Nat) (q : GO → Bool) (z : Zone) (g : Game) (hz : ¬ (z = .stack ∨ z = .outside))
    (r : GO × List GO) (hr : pickOut pl (fun c => nbf z c && q c) g.outside = some r) :
    (EffI.fromOut pl q z).run g = { g with outside := r.2, objs := g.objs ++ [newOut r.1 pl z g.fresh], fresh := g.fresh + 1, evs := g.evs ++ [.zone r.1.p.id g.fresh .outside z] } ∧
      r.1.owner = pl ∧ (newOut r.1 pl z g.fresh).owner = pl ∧ (newOut r.1 pl z g.fresh).zone = z ∧
      r.2.Sublist g.outside ∧ r.1 ∈ g.outside := by
  have hsub := pickOut_sub pl _ g.outside r hr
  refine ⟨by simp [EffI.run, bringOut, hz, hr], ?_, rfl, rfl, hsub.2, hsub.1⟩
  exact pick_owner pl _ g.outside r hr
where
  pick_owner (pl : Nat) (q : GO → Bool) : ∀ (l : List GO) (r : GO × List GO), pickOut pl q l = some r → r.1.owner = pl
    | [], r, h => by simp [pickOut] at h
    | c :: cs, r, h => by
      unfold pickOut at h; split at h
      · rename_i hc; cases h; simp at hc; exact hc.1
      · cases hp : pickOut pl q cs with
        | none => rw [hp] at h; cases h
        | some r' => rw [hp] at h; cases h; exact pick_owner pl q cs r' hp

end CR.CovW1b_K10

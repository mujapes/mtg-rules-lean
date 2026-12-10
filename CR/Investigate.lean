import CR.EffDraw
/-!
# 701.16a investigate, 111.10f Clue tokens, on the real Game (R25)

"Investigate" = create a Clue token (701.16a): the loop's `EffI.token` with the Clue profile under
the investigating player. The Clue's ability "{2}, Sacrifice this token: Draw a card" resolves to the
effect draw `EffI.draw` (R25), so cracking a Clue with an empty library sets the 704.5b flag.
The Clue profile itself (colorless Clue artifact token) is card data: `clue` is any profile.
-/
namespace CR.Investigate
open CR CR.Gm CR.GameValid

/-- 701.16a: pl investigates -/
def investigateE (clue : SB.Perm) (pl : Nat) : EffI := .token { clue with ctrl := pl }

/-- 701.16a + 111.2: one new token object on the battlefield, owned by the investigator, with a
creation event; nothing that existed is changed -/
theorem investigate_run (clue : SB.Perm) (pl : Nat) (g : Game) :
    ((investigateE clue pl).run g).fresh = g.fresh + 1 ∧
    ((investigateE clue pl).run g).evs = g.evs ++ [.created g.fresh] ∧
    (∃ o ∈ ((investigateE clue pl).run g).objs, o.zone = .battlefield ∧ o.token = true ∧ o.owner = pl ∧ o.p.id = g.fresh) ∧
    (∀ o ∈ g.objs, o ∈ ((investigateE clue pl).run g).objs) := by
  refine ⟨rfl, rfl, ⟨_, (create_new g _).2.2, rfl, rfl, rfl, ?_⟩, create_keeps g _⟩
  simp [SB.Perm.setF]

/-- investigating n times = n Clues (701.16a, each a separate creation) -/
def investigateN (clue : SB.Perm) (pl : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | n + 1 => .seq (investigateE clue pl) (investigateN clue pl n)

theorem investigateN_fresh (clue : SB.Perm) (pl : Nat) : ∀ n (g : Game),
    ((investigateN clue pl n).run g).fresh = g.fresh + n
  | 0, g => rfl
  | n + 1, g => by
      show ((investigateN clue pl n).run ((investigateE clue pl).run g)).fresh = _
      rw [investigateN_fresh clue pl n]; show g.fresh + 1 + n = _; omega

/-- 111.10f: the Clue ability's effect: its controller draws a card -/
def clueEffect (pl : Nat) : EffI := .draw pl

/-- 111.10f + 121.4 + 704.5b: cracking a Clue with an empty library flags the loss -/
theorem clue_empty_loses (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = false)
    (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = false) :
    ∃ p', ((clueEffect pl).run g).pls[pl]? = some p' ∧ SB.loses p' = true :=
  EffDraw.draw_none_loses pl g h p hp hl

end CR.Investigate

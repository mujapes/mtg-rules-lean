import CR.GameValidP3
/-!
# 701.70 recruit on the loop's effects (R24)

701.70a "Recruit" = draw a card, then discard a card; if a nonland card was discarded this way,
create a 1/1 white Human Soldier creature token. As one loop effect `recruitE pl c sol`:
* the draw is the loop's top-card move (`EffI.first (isZ .library pl) .hand`, 121.1, as mill and
  draw use it; an empty library draws nothing here and does NOT set the 704.5b flag that drawG sets:
  deviation, GAPS 323)
* the discarded card `c` is the player's choice (608.2d), read AFTER the draw (it may be the drawn
  card), and must be in a hand (701.9a); the token profile `sol` is the instruction's data
* the token is created exactly when the discarded card was a nonland card (701.70a "this way":
  a card that was not discarded, e.g. not in a hand, gives nothing)
-/
namespace CR.KwRecruit
open CR CR.Gm CR.GameValid

/-- card c in a hand -/
def handCard (g : Game) (c : Nat) : Option GO := g.objs.find? (fun o => o.p.id == c && o.zone == .hand)

/-- 0: c is not in a hand; 1: a nonland card in a hand; 2: a land card in a hand -/
def kindOf (g : Game) (c : Nat) : Nat :=
  match handCard g c with
  | none => 0
  | some o => if o.p.hasType SB.CT.land then 2 else 1

def drawE (pl : Nat) : EffI := .draw pl   -- R25: the effect draw (121.4: empty library sets the 704.5b flag)

def recruitE (pl c : Nat) (sol : SB.Perm) : EffI :=
  .seq (drawE pl) (.look (fun g => kindOf g c) (fun b =>
    if b = 0 then .prims 0 [] else .seq (.move c .graveyard) (if b = 1 then .token sol else .prims 0 [])))

theorem recruit_run (pl c : Nat) (sol : SB.Perm) (g : Game) :
    (recruitE pl c sol).run g =
      let g1 := (drawE pl).run g
      (if kindOf g1 c = 0 then EffI.prims 0 [] else .seq (.move c .graveyard)
        (if kindOf g1 c = 1 then .token sol else .prims 0 [])).run g1 := rfl

/-- 701.70a: a nonland card discarded: discard, then one token -/
theorem recruit_nonland (pl c : Nat) (sol : SB.Perm) (g : Game) (h : kindOf ((drawE pl).run g) c = 1) :
    (recruitE pl c sol).run g = create ((EffI.move c .graveyard).run ((drawE pl).run g)) sol := by
  rw [recruit_run]; simp only [h]; rfl

/-- 701.70a: a land card discarded: discard only, no token -/
theorem recruit_land (pl c : Nat) (sol : SB.Perm) (g : Game) (h : kindOf ((drawE pl).run g) c = 2) :
    (recruitE pl c sol).run g = (EffI.move c .graveyard).run ((drawE pl).run g) := by
  rw [recruit_run]; simp only [h]; rfl

/-- 701.9a: nothing to discard under that name: only the draw -/
theorem recruit_none (pl c : Nat) (sol : SB.Perm) (g : Game) (h : kindOf ((drawE pl).run g) c = 0) :
    (recruitE pl c sol).run g = (drawE pl).run g := by
  rw [recruit_run]; simp only [h]; rfl

theorem kind_cases (g : Game) (c : Nat) : kindOf g c = 0 ∨ kindOf g c = 1 ∨ kindOf g c = 2 := by
  unfold kindOf; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- 701.70a: the token comes exactly with a nonland discard: the number of objects created beyond
the moves is one for a nonland card and zero otherwise -/
theorem recruit_token_iff (pl c : Nat) (sol : SB.Perm) (g : Game) :
    ((recruitE pl c sol).run g).evs = ((EffI.move c .graveyard).run ((drawE pl).run g)).evs ++
        [.created ((EffI.move c .graveyard).run ((drawE pl).run g)).fresh] ↔
      kindOf ((drawE pl).run g) c = 1 := by
  rcases kind_cases ((drawE pl).run g) c with h | h | h
  · rw [recruit_none pl c sol g h, h]
    constructor
    · intro he
      have hl := congrArg List.length he
      have : ((EffI.move c .graveyard).run ((drawE pl).run g)).evs.length ≥ ((drawE pl).run g).evs.length := by
        simp only [EffI.run, StickerClock.renewMoved]; split
        · exact Nat.le_refl _
        · rw [entZ_other _ _ _ (by decide)]; unfold moveFirst; split
          · exact Nat.le_refl _
          · simp
      simp at hl; omega
    · intro h; cases h
  · rw [recruit_nonland pl c sol g h, h]; simp [create]
  · rw [recruit_land pl c sol g h, h]
    constructor
    · intro he; have := congrArg List.length he; simp at this
    · intro h; cases h

end CR.KwRecruit

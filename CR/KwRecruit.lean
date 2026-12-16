import CR.ReplGame
/-! # 701.70 recruit and the shared nonland discard check -/
namespace CR.KwRecruit
open CR CR.Gm CR.GameValid

/-- The chosen card must be in the discarding player's hand. -/
def nonlandInHand (g : Game) (pl c : Nat) : Bool :=
  (findHand g pl c).any (fun o => !o.p.hasType SB.CT.land)

/-- A hidden discard supplies characteristics if the payment or effect revealed
that card to everyone. Match both identities across the zone change. -/
def publicDiscardSince (g : Game) (start revealStart card : Nat) : Bool :=
  let reveals := g.rvl.drop revealStart
  (g.evs.drop start).any fun
    | .zone old new .hand to =>
      old == card && to != .hand &&
        ((publicZ to && !downNow g new) ||
          reveals.contains (old, none) || reveals.contains (new, none))
    | _ => false

def drawE (pl : Nat) : EffI := .draw pl

/-- Read the card's type before attempting the discard, then count it only
if the attempted discard caused that hand object to leave. -/
def discardThen (pl c : Nat) (k : Bool → EffI) : EffI :=
  .look (fun g => if nonlandInHand g pl c then g.evs.length + 1 else 0) fun marker =>
    .look (·.rvl.length) fun revealStart =>
      .seq (ReplGame.registeredDiscard pl c) (.look
        (fun g => if marker > 0 && publicDiscardSince g (marker - 1) revealStart c then 1 else 0)
        (fun count => k (count == 1)))

theorem discardThen_run (pl c : Nat) (k : Bool → EffI) (g : Game) :
    (discardThen pl c k).run g =
      let after := (ReplGame.registeredDiscard pl c).run g
      (k (nonlandInHand g pl c && publicDiscardSince after g.evs.length g.rvl.length c)).run after := by
  cases h : nonlandInHand g pl c <;> simp [discardThen, EffI.run, h]
  split <;> simp_all

theorem repl_discardThen_run (pl c : Nat) (k : Bool → EffI) (g : Game) :
    (ReplGame.replT (discardThen pl c k)).run g =
      let after := (ReplGame.replT (ReplGame.registeredDiscard pl c)).run g
      (ReplGame.replT
        (k (nonlandInHand g pl c && publicDiscardSince after g.evs.length g.rvl.length c))).run after := by
  cases h : nonlandInHand g pl c <;> simp [discardThen, ReplGame.replT, EffI.run, h]
  split <;> simp_all

def recruitE (pl c : Nat) (sol : SB.Perm) : EffI :=
  .seq (drawE pl) (discardThen pl c fun nonland =>
    if nonland then .token sol else .prims 0 [])

theorem recruit_run (pl c : Nat) (sol : SB.Perm) (g : Game) :
    (recruitE pl c sol).run g =
      let before := (drawE pl).run g
      let after := (ReplGame.registeredDiscard pl c).run before
      if nonlandInHand before pl c && publicDiscardSince after before.evs.length before.rvl.length c
      then create after sol else after := by
  simp only [recruitE, EffI.run, discardThen_run]
  split <;> simp_all [EffI.run, runPrims]

/-- 701.70a: a nonland discard creates a token. -/
theorem recruit_nonland (pl c : Nat) (sol : SB.Perm) (g : Game)
    (nonland : nonlandInHand ((drawE pl).run g) pl c = true)
    (discarded : publicDiscardSince
      ((ReplGame.registeredDiscard pl c).run ((drawE pl).run g)) ((drawE pl).run g).evs.length
      ((drawE pl).run g).rvl.length c = true) :
    (recruitE pl c sol).run g =
      create ((ReplGame.registeredDiscard pl c).run ((drawE pl).run g)) sol := by
  simp [recruit_run, nonland, discarded]

#guard
  let hidden : Game :=
    { objs := [], pls := [], fresh := 3,
      evs := [.zone 1 2 .hand .library], rvl := [(1, none), (2, some 0)] }
  publicDiscardSince hidden 0 0 1 &&
    !publicDiscardSince hidden 0 1 1 &&
    !publicDiscardSince { hidden with rvl := [(3, none)] } 0 0 1 &&
    publicDiscardSince { hidden with rvl := [(2, some 0), (2, none)] } 0 1 1

#guard
  let card : SB.Perm :=
    { id := 1, ctrl := 0, name := 1, tough := 0, damage := 0, dt := false,
      legend := false, kwp := [(260, 0)] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [{ zone := .hand, p := card }], pls := [player], fresh := 2,
      kwT := [{ flag := 260, zone := .exile, pat := fun _ _ _ _ => none }],
      ext := fun tag => if tag = Mad.madnessFlagsTag then [[260, 0]] else [] }
  let ext tag := if tag = ReplGame.rTag then [[-1, 0, 6, 1, 1, 3, 2, 0, 0, -1, 1]] else g.ext tag
  let run (before : Game) := (ReplGame.replT (recruitE 0 1 { card with kwp := [] })).run before
  let exiled := run g
  let hidden := run { g with ext := ext }
  let shownExt tag := if tag = ReplGame.rTag then
    [[-1, 0, 6, 1, 1, 3, Int.ofNat ReplGame.revealRedirectAct, 0, 0, -1, 1]] else g.ext tag
  let shown := run { g with ext := shownExt }
  exiled.evs.contains (Mad.madnessExiledEvent 2 260 0) &&
    exiled.evs.contains (.created 3) &&
    (objById hidden 2).any (fun o => o.zone == .library) &&
    !hidden.evs.contains (.created 3) && !hidden.evs.contains (Mad.madnessExiledEvent 2 260 0) &&
    (objById shown 2).any (fun o => o.zone == .library) &&
    shown.rvl.contains (2, none) && shown.evs.contains (.created 3)

end CR.KwRecruit

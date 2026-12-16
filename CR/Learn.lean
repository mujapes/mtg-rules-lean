import CR.CovR93
import CR.ReplGame
import CR.Madness

/-! # 701.48: learn as an effect on the game loop -/
namespace CR.Learn
open CR CR.Gm CR.GameValid

/-- The usual discard replacement may change the destination. Count only
a new zone change of the chosen hand card that actually left the hand. -/
def discardedSince (g : Game) (start id : Nat) : Bool :=
  (g.evs.drop start).any fun
    | .zone old _ .hand to => old == id && to != .hand
    | _ => false

def learnDiscard (player id : Nat) : EffI :=
  CR.Mad.discardWithRegisteredMadness player id

/-- Reveal the selected Lesson to all players before trying to bring it in.
The card data supplies the Lesson subtype predicate. -/
def takeLesson (isLesson : GO → Bool) (player : Nat) (choice : Option Nat) : EffI :=
  match choice with
  | none => .prims 0 []
  | some id =>
    let candidate := fun o : GO => o.p.id == id && isLesson o && !o.copy && !o.token
    .look (fun g => if (pickOut player candidate g.outside).isSome then 1 else 0)
      (fun present => if present = 1 then
        .seq (CovR93.revealE [id]) (.fromOut player candidate .hand)
        else .prims 0 [])

def learn (isLesson : GO → Bool) (player : Nat) (discard lesson : Option Nat) : EffI :=
  match discard with
  | none => takeLesson isLesson player lesson
  | some id =>
    .look (fun g => g.evs.length) fun start =>
      .seq (learnDiscard player id)
        (.look (fun g => if discardedSince g start id then 1 else 0)
          (fun discarded => if discarded = 1 then .draw player else takeLesson isLesson player lesson))

theorem learn_after_discard (isLesson : GO → Bool) (player id : Nat) (lesson : Option Nat)
    (g : Game) :
    let afterDiscard := (learnDiscard player id).run g
    (learn isLesson player (some id) lesson).run g =
      if discardedSince afterDiscard g.evs.length id then (EffI.draw player).run afterDiscard
      else (takeLesson isLesson player lesson).run afterDiscard := by
  simp only [learn, EffI.run]
  split <;> simp_all [EffI.run]

/-- The resolution loop applies replacements to the discard, draw and
Lesson move separately. The branch tests the resulting discard event. -/
theorem repl_learn_after_discard (isLesson : GO → Bool) (player id : Nat)
    (lesson : Option Nat) (g : Game) :
    let afterDiscard := (ReplGame.replT (learnDiscard player id)).run g
    (ReplGame.replT (learn isLesson player (some id) lesson)).run g =
      if discardedSince afterDiscard g.evs.length id then
        (ReplGame.replT (.draw player)).run afterDiscard
      else (ReplGame.replT (takeLesson isLesson player lesson)).run afterDiscard := by
  simp only [learn, ReplGame.replT, EffI.run]
  split <;> simp_all [ReplGame.replT]

theorem learn_without_discard (isLesson : GO → Bool) (player : Nat) (lesson : Option Nat)
    (g : Game) : (learn isLesson player none lesson).run g = (takeLesson isLesson player lesson).run g := rfl

theorem takeLesson_spec (isLesson : GO → Bool) (player id : Nat) (g : Game) :
    let candidate := fun o : GO => o.p.id == id && isLesson o && !o.copy && !o.token
    (takeLesson isLesson player (some id)).run g =
      if (pickOut player candidate g.outside).isSome then
        bringOut (CovR93.revealG [id] g) player candidate .hand else g := by
  simp only [takeLesson, EffI.run]
  split <;> simp_all [EffI.run, CovR93.revealE, runPrims]

#guard
  let handCard : SB.Perm :=
    { id := 1, ctrl := 0, name := 1, tough := 0, damage := 0, dt := false,
      legend := false, kwp := [(260, 0)] }
  let libraryCard := { handCard with id := 2, kwp := [] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let board : Game :=
    { objs := [{ zone := .hand, p := handCard }, { zone := .library, p := libraryCard }],
      pls := [player, player], fresh := 3 }
  let zero : Cost := ⟨{}, 0, 0, {}⟩
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => zero, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true }
  (Mad.configureMadness rules board 260 (fun _ => zero)).any fun (_, ready) =>
    let competing := { ready with ext := fun tag =>
      if tag = ReplGame.rTag then [[-1, 0, 6, 1, 1, 3, 2, 6, 0, -1, 1]] else ready.ext tag }
    let pick (slot : Nat) :=
      { competing with picks := fun key =>
        if key = (0, ReplGame.rKey + competing.evs.length) then slot else 0 }
    let after := (ReplGame.replT (learn (fun _ => false) 0 (some 1) none)).run (pick 1)
    let redirected := (ReplGame.replT (learn (fun _ => false) 0 (some 1) none)).run (pick 0)
    (objById redirected 3).any (fun o => o.zone == .command) &&
      !redirected.evs.contains (Mad.madnessExiledEvent 3 260 0) &&
      (redirected.ext ReplGame.rTag).isEmpty &&
      after.evs.contains (Mad.madnessExiledEvent 3 260 0) &&
      (objById after 4).any (fun o => o.zone == .hand)

end CR.Learn

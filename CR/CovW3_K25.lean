import CR.KwConnive
import CR.ActEv
import CR.ReplGame
/-!
# W3 K25: connive N in the rule's order (701.50d) with its completion event (701.50f)

701.50d: "the permanent's controller draws N cards, discards N cards, then puts a number of +1/+1
counters on the permanent equal to the number of nonland cards discarded this way". On the machine:
N draws (EffI.draw), then the N chosen discards (each card's kind read as it is discarded, KwRecruit
.kindOf: 0 not in hand, 1 nonland, 2 land), then the counters (Prim.plus, nothing if the permanent is
gone, 701.50b), then the connive event [15, permanent, N] (ActEv, 701.50f) — whatever was possible.
-/
namespace CR.CovW3_K25
open CR CR.Gm CR.GameValid CR.KwRecruit CR.ActEv

def drawN (pl : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | n + 1 => .seq (drawE pl) (drawN pl n)

private def replacementDrawExample : Game :=
  let face : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1 }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .library, p := face }, { zone := .library, p := { face with id := 2 } }]
    pls := [player], fresh := 3
    ext := fun tag => if tag = ReplGame.rTag then [[-1, 0, 5, 0, -1, -1, 0, 0, 0, -1, 1]] else [] }

example :
    let result := (ReplGame.replacementDrawsAfter (.prims 0 [.life 0 (-1)]) [0, 0]).run replacementDrawExample
    (result.evs.filter (fun e => match e with | .zone .. | .lifeChg .. => true | _ => false)) =
      [.lifeChg 0 (-1), .zone 1 3 .library .hand] := by decide

/-! ## 805.6a effects that instruct several players to draw -/

private def drawRankFor (n : Nat) (withinTeam : Game → Nat → Nat) (g : Game) (pl : Nat) : Nat × Nat :=
  (triggerOrderKey g n g.apl pl, if teamTurns g then withinTeam g pl else 0)

private def drawRanksLE (a b : (Nat × Nat) × (Nat × Nat)) : Bool :=
  if a.1.1 = b.1.1 then decide (a.1.2 ≤ b.1.2) else decide (a.1.1 < b.1.1)

private def orderedDraws (rows : List ((Nat × Nat) × (Nat × Nat))) : List (Nat × Nat) :=
  (rows.mergeSort drawRanksLE).map (·.2)

/-- Each row gives the drawing seat and its draw count. Teams go in turn order.
Each team supplies the order of its own seats through the rank function. -/
def teamDrawOrder (g : Game) (n : Nat) (withinTeam : Game → Nat → Nat)
    (requests : List (Nat × Nat)) : List (Nat × Nat) :=
  orderedDraws (requests.map fun row => (drawRankFor n withinTeam g row.1, row))

theorem teamDrawOrder_perm (g : Game) (n : Nat) (withinTeam : Game → Nat → Nat)
    (requests : List (Nat × Nat)) : (teamDrawOrder g n withinTeam requests).Perm requests := by
  unfold teamDrawOrder orderedDraws
  let key := fun row : Nat × Nat => (drawRankFor n withinTeam g row.1, row)
  have h : ((requests.map key).mergeSort drawRanksLE |>.map Prod.snd).Perm
      (requests.map key |>.map Prod.snd) := (List.mergeSort_perm _ _).map Prod.snd
  rw [List.map_map, show Prod.snd ∘ key = id from rfl, List.map_id] at h
  exact h

private def readDrawRanks (key : Game → Nat → Nat × Nat) :
    List (Nat × Nat) → (List ((Nat × Nat) × (Nat × Nat)) → EffI) → EffI
  | [], k => k []
  | row :: rest, k =>
      .look (fun g => (key g row.1).1) fun team =>
        .look (fun g => (key g row.1).2) fun seat =>
          readDrawRanks key rest (fun tail => k (((team, seat), row) :: tail))

private theorem readDrawRanks_run (key : Game → Nat → Nat × Nat) (g : Game) (requests : List (Nat × Nat))
    (k : List ((Nat × Nat) × (Nat × Nat)) → EffI) :
    (readDrawRanks key requests k).run g = (k (requests.map fun row => (key g row.1, row))).run g := by
  induction requests generalizing k with
  | nil => rfl
  | cons row rest ih =>
    simp only [readDrawRanks, EffI.run, ih, List.map_cons]

/-- 805.6a: choose the order before drawing. Each player completes all their
draws before the next player draws. Each draw uses the normal effect primitive. -/
def teamDrawE (n : Nat) (withinTeam : Game → Nat → Nat) (requests : List (Nat × Nat)) : EffI :=
  readDrawRanks (drawRankFor n withinTeam) requests fun rows =>
    (orderedDraws rows).foldr (fun row rest => EffI.seq (ReplGame.drawBatchE row.1 row.2) rest) (EffI.prims 0 [])

theorem teamDrawE_run (g : Game) (n : Nat) (withinTeam : Game → Nat → Nat)
    (requests : List (Nat × Nat)) :
    (teamDrawE n withinTeam requests).run g =
      ((teamDrawOrder g n withinTeam requests).foldr
        (fun row rest => EffI.seq (ReplGame.drawBatchE row.1 row.2) rest) (EffI.prims 0 [])).run g :=
  readDrawRanks_run _ g requests _

/-- discard the chosen cards in order, counting the nonland ones (read as each is discarded); then k
gets the count -/
def discardC (cs : List Nat) (acc : Nat) (k : Nat → EffI) : EffI :=
  match cs with
  | [] => k acc
  | c :: rest => .look (fun g => kindOf g c) fun b =>
      if b = 0 then discardC rest acc k
      else .seq (.move c .graveyard) (discardC rest (if b = 1 then acc + 1 else acc) k)

/-- 701.50d/f: connive N by the controller pl of permanent t with the discards cs (N = cs.length) -/
def conniveNE (pl t : Nat) (cs : List Nat) : EffI :=
  .seq (ReplGame.drawBatchE pl cs.length) (discardC cs 0 fun k => .seq (.prims 0 [.plus t k]) (actEv 15 t cs.length))

theorem drawN_run (pl : Nat) : ∀ n (g : Game), (drawN pl (n + 1)).run g = (drawN pl n).run ((drawE pl).run g)
  | _, _ => rfl

/-- THEOREM (701.50d): all N draws happen first, then the discards: the effect is the discards run on
the game after the N draws -/
theorem connive_draws_first (pl t : Nat) (cs : List Nat) (g : Game) :
    (conniveNE pl t cs).run g = (discardC cs 0 fun k => .seq (.prims 0 [.plus t k]) (actEv 15 t cs.length)).run ((ReplGame.drawBatchE pl cs.length).run g) := rfl

/-- THEOREM (701.50d): discarding one card: a card not in the hand is skipped, a land is discarded and
not counted, a nonland card is discarded and counted -/
theorem discard_step (c : Nat) (rest : List Nat) (acc : Nat) (k : Nat → EffI) (g : Game) :
    (discardC (c :: rest) acc k).run g =
      if kindOf g c = 0 then (discardC rest acc k).run g
      else (discardC rest (if kindOf g c = 1 then acc + 1 else acc) k).run ((EffI.move c .graveyard).run g) := by
  simp only [discardC, EffI.run]; split <;> rfl

/-- THEOREM (701.50d, 701.50b): after the discards the permanent gets exactly as many +1/+1 counters as
nonland cards were discarded (if it is still on the battlefield), and then (701.50f) the connive event
is logged — whatever was possible (N > 0) -/
theorem connive_end (pl t k n : Nat) (g : Game) (hn : n ≠ 0) :
    (EffI.seq (.prims 0 [.plus t k]) (actEv 15 t n)).run g =
      { runPrims 0 g [.plus t k] with evs := (runPrims 0 g [.plus t k]).evs ++ [.ext evTag [15, (t : Int), (n : Int)]] } := by
  show (actEv 15 t n).run (runPrims 0 g [.plus t k]) = _
  rw [actEv_run, if_neg hn]; rfl

/-- THEOREM (701.50e): connive 0 does nothing: no draw, no discard, no counter, no event -/
theorem connive_zero (pl t : Nat) (g : Game) : (conniveNE pl t []).run g = (EffI.prims 0 [.plus t 0]).run g := by
  show (actEv 15 t 0).run ((EffI.prims 0 [.plus t 0]).run ((ReplGame.drawBatchE pl 0).run g)) = _
  rw [actEv_run, if_pos rfl]; rfl

end CR.CovW3_K25

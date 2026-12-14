import CR.CovW1_K25
import CR.Clash
import CR.CovR93
/-!
# W1b K25: clash (701.30a) on the machine

Clash: pl reveals the top card of their library (Game.rvl record shown to all, 701.20), then may put
it on the bottom (their choice, Game.picks (pl, k) = 1) with EffI.arrange; otherwise it stays on top.
Quantified over every game, player and choice.
-/
namespace CR.CovW1b_K25
open CR CR.Gm CR.GameValid CR.CovW1_K25

def revealB (i : Nat) (g : Game) : Game := { g with rvl := g.rvl ++ [(i, none)] }
theorem revealB_book (i : Nat) : BookOnly (revealB i) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 701.30a clash by pl (choice key k) -/
def clashE (pl k : Nat) : EffI :=
  .look (fun g => nthId g pl 0) fun i =>
    .seq (.book (revealB i) (revealB_book i))
      (.look (fun g => g.picks (pl, k)) fun b =>
        if b = 1 then .arrange pl (fun _ o => o.p.id == i) false (fun _ _ => 0) else .book (fun g => g) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

/-- 701.30a: the top card is revealed to all players -/
theorem clash_reveals (pl k : Nat) (g : Game) : (nthId g pl 0, none) ∈ ((clashE pl k).run g).rvl := by
  by_cases hp : g.picks (pl, k) = 1 <;> simp [clashE, EffI.run, revealB, hp, arrObjs]

/-- 701.30a: if the player chooses the bottom, that card goes to the bottom of the library (the rest
keeps its order); otherwise the library is unchanged -/
theorem clash_bottom (pl k : Nat) (g : Game) (hb : g.picks (pl, k) = 1) :
    lib ((clashE pl k).run g) pl =
      (lib g pl).filter (fun o => !(o.p.id == nthId g pl 0)) ++ arrSel g pl (fun o => o.p.id == nthId g pl 0) (fun _ => 0) := by
  have h := arrange_bottom (revealB (nthId g pl 0) g) pl (fun _ o => o.p.id == nthId g pl 0) (fun _ _ => 0)
  simp only [clashE, EffI.run, revealB, hb, ite_true]
  exact h

theorem clash_stays (pl k : Nat) (g : Game) (hb : g.picks (pl, k) ≠ 1) :
    lib ((clashE pl k).run g) pl = lib g pl := by
  simp [clashE, EffI.run, hb, revealB, lib]

/-! ## Clashing with an opponent -/

def clashOpponent (g : Game) (player key : Nat) : Option Nat :=
  let opponents := (List.range g.pls.length).filter fun seat =>
    seat != player && liveP g seat && teamOf g seat != teamOf g player
  let choice := g.picks (player, key)
  if opponents.contains choice then some choice else opponents.head?

def clashWinner (player opponent : Nat) (own other : Option Nat) : Option Nat :=
  if Clash.wins own [other] then some player
  else if Clash.wins other [own] then some opponent
  else none

private def clashTop (player : Nat) (g : Game) : List Nat :=
  ((lib g player).head?.map (·.p.id)).toList

private def chooseClashBottom (player key : Nat) (cards : List Nat) (use : EffI → EffI) : EffI :=
  match cards with
  | [] => use (.prims 0 [])
  | id :: _ =>
    .look (fun g => g.picks (player, key)) fun chosen =>
      use (if chosen = 1 then .arrange player (fun _ o => o.p.id == id) false (fun _ _ => 0)
        else .prims 0 [])

private def placeClashCards (n active key player opponent : Nat) (own other : List Nat) : EffI :=
  let place first a second b :=
    chooseClashBottom first key a fun placeFirst =>
      chooseClashBottom second key b fun placeSecond => .seq placeFirst placeSecond
  .look (fun g => if triggerOrderKey g n active player ≤ triggerOrderKey g n active opponent then 1 else 0)
    fun ownFirst => if ownFirst = 1 then place player own opponent other else place opponent other player own

/-- Both top-card identities are captured before one public reveal.
Both APNAP choices precede the library arrangements and the continuation. -/
def clashPair (n active key player opponent : Nat) (manaValue : GO → Nat)
    (onWinner : Option Nat → EffI) : EffI :=
  let mv (g : Game) (cards : List Nat) := (cards.head?.bind (objById g)).map manaValue
  ReplGame.lookL (clashTop player) fun own =>
    ReplGame.lookL (clashTop opponent) fun other =>
      .seq (CovR93.revealE (own ++ other))
        (ReplGame.lookL (fun g => (clashWinner player opponent (mv g own) (mv g other)).toList)
          fun winner => .seq (placeClashCards n active key player opponent own other) (onWinner winner.head?))

def clashWithOpponent (n active player opponentKey bottomKey : Nat) (manaValue : GO → Nat)
    (onWinner : Option Nat → EffI) : EffI :=
  ReplGame.lookL (fun g => (clashOpponent g player opponentKey).toList) fun
  | opponent :: _ => clashPair n active bottomKey player opponent manaValue onWinner
  | [] => onWinner none

theorem clashWinner_tied (player opponent value : Nat) :
    clashWinner player opponent (some value) (some value) = none := by
  simp [clashWinner, Clash.tie_no_win]

theorem clashWinner_strict (player opponent own other : Nat) (h : other < own) :
    clashWinner player opponent (some own) (some other) = some player := by
  simp [clashWinner, Clash.wins, h]

theorem clashWinner_empty (player opponent value : Nat) :
    clashWinner player opponent none (some value) = some opponent := by
  simp [clashWinner, Clash.wins]

end CR.CovW1b_K25

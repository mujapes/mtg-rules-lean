import CR.LifeGame
import CR.GameValidStackP7

/-!
# 702.112 renown / 702.101 extort
* renown N: whenever it deals combat damage to a player, if it isn't renowned, put N +1/+1
  counters on it and it becomes renowned (intervening if, 603.4: one renown per creature)
* extort: whenever you cast a spell, you may pay {W/B}; if you do, each opponent loses 1 life and
  you gain life equal to the total life lost this way
-/
namespace CR.Ext

structure R where
  plus : Nat
  renowned : Bool

def renown (n : Nat) (r : R) : R := if r.renowned then r else ⟨r.plus + n, true⟩
theorem renown_once (n m : Nat) (r : R) : renown m (renown n r) = renown n r := by
  unfold renown; split <;> simp_all

/-- extort: opponents' life losses (a player at ≤ 0 still loses; life can go negative, 119.4/104.3a SBA later) -/
def extort (oppsLife : List Int) : List Int × Int := (oppsLife.map (· - 1), oppsLife.length)

theorem extort_gain (l : List Int) : (extort l).2 = l.length := rfl
/-- total life is conserved between you and your opponents in a two-player game -/
theorem extort_zero_sum (o me : Int) : ((extort [o]).1.sum + (me + (extort [o]).2)) = o + me := by
  simp [extort]; omega
open CR.Gm CR.GameValid CR.GameValidStack

/-- A registered battlefield instance triggers on its own controller's cast. -/
def extortRow (flag : Nat) : KT where
  flag := flag
  pat := fun _ permanent _ event => match event with
    | .cast spell _ caster => if caster == permanent.p.ctrl then some spell else none
    | _ => none

theorem extortRow_cast (flag : Nat) (view : GV) (permanent : GO) (parameter spell name : Nat) :
    (extortRow flag).pat view permanent parameter (.cast spell name permanent.p.ctrl) = some spell := by
  simp [extortRow]

def extortOpponents (g : Game) (player : Nat) : List Nat :=
  (List.range g.pls.length).filter fun opponent => opposingTeam g player opponent && liveP g opponent

def extortActualLoss (opponents : List Nat) (events : List Event) : Nat :=
  events.foldl (fun total event => match event with
    | .lifeChg player delta => if opponents.contains player then total + (-delta).toNat else total
    | _ => total) 0

/-- After the optional payment, count the losses that actually occurred
in this effect, then propose the corresponding gain. -/
def paidExtort (source player : Nat) : EffI :=
  ReplGame.lookL (fun g => extortOpponents g player) fun opponents =>
    .look (fun g => g.evs.length) fun start =>
      .seq (.prims source (opponents.map (fun opponent => .life opponent (-1))))
        (.look (fun g => extortActualLoss opponents (g.evs.drop start)) fun gained =>
          .prims source [.life player (Int.ofNat gained)])

theorem paidExtort_replaced_run (source player : Nat) (g : Game) :
    let opponents := extortOpponents g player
    let after := (ReplGame.replT (.prims source (opponents.map (fun p => .life p (-1))))).run g
    let loss := extortActualLoss opponents (after.evs.drop g.evs.length)
    (ReplGame.replT (paidExtort source player)).run g =
      (ReplGame.replT (.prims source [.life player (Int.ofNat loss)])).run after := by
  unfold paidExtort
  rw [ReplGame.replT_lookL, ReplGame.lookL_run]
  rfl

#guard
  let player (life : Int) : SB.Pl :=
    { life, poison := 0, drewEmpty := false, lost := false }
  let replacements : List (List Int) :=
    [[-1, 0, 4, 1, -1, -1, 11, 0, 0, -1, 0],
     [-1, 0, 4, 2, -1, -1, 4, 2, 0, -1, 0]]
  let g : Game :=
    { objs := [], pls := [player 20, player 20, player 20], fresh := 8,
      evs := [.lifeChg 2 (-10)], ext := fun tag => if tag == ReplGame.rTag then replacements else [] }
  let after := (ReplGame.replT (paidExtort 7 0)).run g
  after.pls.map (·.life) == [22, 20, 18] &&
    (after.evs.drop g.evs.length).filter (fun e => match e with
      | .lifeChg _ _ => true
      | _ => false) == [.lifeChg 2 (-2), .lifeChg 0 2]

end CR.Ext

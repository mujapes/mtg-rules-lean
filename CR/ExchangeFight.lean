import CR.UNowPT
import CR.ReplGame
/-!
# GAP 97 (701.12a): exchange is all-or-nothing -> two phases: feasibility check, then apply.
# GAP 98 (701.12c/g): life exchange = gain/loss events. Rulings: if a player can't gain (lose)
life, the exchange with a higher (lower) total WON'T HAPPEN — neither life total changes.
So the can't-gain/lose check is part of phase 1 feasibility; no partial results from that.
(Replacement effects on the resulting gain/loss may still change amounts — 701.12c says so.)
# GAP 99 (701.14b): fight needs both creatures still legal; else nothing happens.
-/
namespace CR.ExchangeFight

structure P where
  life : Int
  cantGain : Bool
  cantLose : Bool

def feasible (a b : P) : Bool :=
  !(a.cantGain && b.life > a.life) && !(a.cantLose && b.life < a.life) &&
  !(b.cantGain && a.life > b.life) && !(b.cantLose && a.life < b.life)

def exchange (a b : P) : P × P :=
  if feasible a b then ({ a with life := b.life }, { b with life := a.life }) else (a, b)

theorem blocked_no_change : exchange ⟨5, true, false⟩ ⟨10, false, false⟩
    = (⟨5, true, false⟩, ⟨10, false, false⟩) := rfl
theorem normal_swap : exchange ⟨5, false, false⟩ ⟨10, false, false⟩
    = (⟨10, false, false⟩, ⟨5, false, false⟩) := rfl

def fight (aLegal bLegal : Bool) (pa pb : Nat) : Option (Nat × Nat) :=
  if aLegal && bLegal then some (pb, pa) else none   -- damage dealt TO a, TO b

theorem one_illegal_nothing (pa pb : Nat) : fight true false pa pb = none := rfl

/-! ## 701.12g: exchange values on the game -/

open CR CR.Gm CR.GameValid

inductive NumericalValue where
  | life (player : Nat)
  | power (id : Nat)
  | toughness (id : Nat)
  deriving DecidableEq

abbrev ReadPT := Game → GO → Int × Int

/-- Signed power and toughness from the canonical layer pass. -/
def livePT (base : Nat → Int × Int) (abilities : Nat → List UNowPT.PAb) : ReadPT :=
  fun g o => ((UNowPT.uAll g.tbase base abilities (UNowPT.erase g) (UNowPT.eraseO o) o.p.id).2.pt)

private def creature (g : Game) (id : Nat) : Option GO :=
  (findBf g id).filter (fun o => !(g.out.any (·.1 == id)) && (UNow.uNow g.tbase g o id).ty.cre)

def readValue (pt : ReadPT) (g : Game) : NumericalValue → Option Int
  | .life player => if liveP g player then some (lifeV g player) else none
  | .power id => (creature g id).map (fun o => (pt g o).1)
  | .toughness id => (creature g id).map (fun o => (pt g o).2)

private def lifePart (value : NumericalValue) (delta : Int) : List Prim :=
  match value with
  | .life player => [.life player delta]
  | _ => []

private def ptPart (value : NumericalValue) (other stamp endAt : Int) : List (List Int) :=
  match value with
  | .power id => [[(id : Int), 3, other, 0, stamp, endAt]]
  | .toughness id => [[(id : Int), 4, 0, other, stamp, endAt]]
  | .life _ => []

private def closeExchangePT (a b : NumericalValue) (x y : Int) (eot : Bool) (g : Game) : Game :=
  let endAt : Int := if eot then g.cleanups else -1
  let rows := ptPart a y g.fresh endAt ++ ptPart b x g.fresh endAt
  if rows.isEmpty then g else
    { g with fresh := g.fresh + 1
             ext := fun tag => if tag == UNowPT.ptTag then g.ext tag ++ rows else g.ext tag }

private theorem closeExchangePT_book (a b : NumericalValue) (x y : Int) (eot : Bool) :
    BookOnly (closeExchangePT a b x y eot) := by
  intro g
  cases a <;> cases b <;> simp [closeExchangePT, ptPart]

/-- 810.9e: teammates sharing one life total cannot exchange that
total with each other. -/
def exchangeRecipientsLegal (g : Game) : NumericalValue → NumericalValue → Bool
  | .life first, .life second => !shared g || teamOf g first != teamOf g second
  | _, _ => true

private def exchangeInputs (pt : ReadPT) (source : Nat) (a b : NumericalValue) (g : Game) : List Nat :=
  match readValue pt g a, readValue pt g b with
  | some x, some y =>
    let lifeChanges := lifePart a (y - x) ++ lifePart b (x - y)
    if a != b && exchangeRecipientsLegal g a b && lifeChanges.all (fun p => !ReplGame.costProhibited g (.prim source p)) then
      [ReplGame.i2s x, x.natAbs, ReplGame.i2s y, y.natAbs]
    else []
  | _, _ => []

/-- Read both values before creating either effect. A prohibited life gain
or loss prevents the entire exchange. Ordinary replacements can still
modify a legal gain or loss. The 7b rows share the exchange's timestamp. -/
def exchangeValues (pt : ReadPT) (source : Nat) (a b : NumericalValue) (eot : Bool := false) : EffI :=
  ReplGame.lookL (exchangeInputs pt source a b) fun
  | [xs, xv, ys, yv] =>
    let x := ReplGame.si2 xs xv
    let y := ReplGame.si2 ys yv
    .seq (.prims source (lifePart a (y - x) ++ lifePart b (x - y)))
      (.book (closeExchangePT a b x y eot) (closeExchangePT_book a b x y eot))
  | _ => .prims 0 []

theorem exchangeValues_unavailable (pt : ReadPT) (source : Nat) (a b : NumericalValue) (eot : Bool)
    (g : Game) (missing : readValue pt g a = none) :
    (exchangeValues pt source a b eot).run g = g := by
  unfold exchangeValues
  rw [ReplGame.lookL_run]
  simp [exchangeInputs, missing, EffI.run, runPrims]

theorem teammates_cannot_exchange_life (pt : ReadPT) (source first second : Nat) (eot : Bool)
    (g : Game) (together : shared g = true) (teammates : teamOf g first = teamOf g second) :
    (exchangeValues pt source (.life first) (.life second) eot).run g = g := by
  unfold exchangeValues
  rw [ReplGame.lookL_run]
  cases hf : readValue pt g (.life first) <;> cases hs : readValue pt g (.life second) <;>
    simp [exchangeInputs, exchangeRecipientsLegal, hf, hs, together, teammates, EffI.run, runPrims]

end CR.ExchangeFight

import CR.GameValidAllP1

/-!
# 701.43 exert: a "doesn't untap during your next untap step" flag
* 701.43a/b exerting sets the flag; exerting again before that untap step changes nothing
  (all such effects expire at the same untap step)
* 701.43c only battlefield objects can be exerted
* the controller's next untap step: exerted permanents stay as they are, and the flag clears
-/
namespace CR.Exert

structure P where
  onBf : Bool
  tapped : Bool
  exerted : Bool := false

def exert (p : P) : P := if p.onBf then { p with exerted := true } else p

/-- the controller's untap step (502.3) with 701.43 -/
def untap (p : P) : P := if p.exerted then { p with exerted := false } else { p with tapped := false }

theorem exert_twice (p : P) : exert (exert p) = exert p := by unfold exert; split <;> simp_all

theorem exert_offbf (p : P) (h : p.onBf = false) : exert p = p := by simp [exert, h]

theorem exerted_stays_tapped (p : P) (h : p.onBf = true) : (untap (exert p)).tapped = p.tapped := by
  simp [exert, untap, h]

/-- the effect lasts one untap step only -/
theorem untaps_after (p : P) (h : p.onBf = true) : (untap (untap (exert p))).tapped = false := by
  simp [exert, untap, h]

/-- exerting twice expires at the same untap step as once (701.43b) -/
theorem twice_same_expiry (p : P) : untap (exert (exert p)) = untap (exert p) := by rw [exert_twice]
end CR.Exert

namespace CR.Exert
open CR CR.Gm CR.GameValid CR.GameValidAll

def exertedEvent (player id : Nat) : Event :=
  .ext exertTag [player, id]

/-- 701.43a–c: an eligible permanent can be exerted while untapped or
already exerted. Every exert logs its own event. -/
def exertGame (player id : Nat) (g : Game) : Game :=
  if liveP g player && (findBf g id).isSome && !isOut g id then
    let row := [(player : Int), (id : Int)]
    { g with
      evs := g.evs ++ [exertedEvent player id]
      ext := fun tag => if tag = exertTag && !(g.ext tag).contains row then g.ext tag ++ [row] else g.ext tag }
  else g

private theorem exertGame_book (player id : Nat) : BookOnly (exertGame player id) := by
  intro g
  unfold exertGame
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def exertEffect (player id : Nat) : EffI := .book (exertGame player id) (exertGame_book player id)

theorem exertGame_off_battlefield (player id : Nat) (g : Game) (absent : findBf g id = none) :
    (exertEffect player id).run g = g := by
  simp [exertEffect, EffI.run, exertGame, absent]

theorem exertGame_records (player id : Nat) (g : Game) (live : liveP g player = true)
    (present : (findBf g id).isSome = true) (phasedIn : isOut g id = false) :
    let next := (exertEffect player id).run g
    next.evs = g.evs ++ [exertedEvent player id] ∧
      [(player : Int), (id : Int)] ∈ next.ext exertTag := by
  simp only [exertEffect, EffI.run, exertGame, live, present, phasedIn, Bool.and_self,
    Bool.not_false, ite_true, true_and, eq_self]
  split <;> simp_all

theorem exert_prevents_untap (g : Game) (ap : Nat) (o : GO)
    (restricted : exertActive g ap o.p.id = true) :
    (untapIn g ap o).p.tapped = o.p.tapped ∧
      (untapIn g ap o).p.ctrs = o.p.ctrs := by
  unfold untapIn
  split
  · simp
  · by_cases battlefield : onBf o = true
    · simp [restricted, battlefield]
    · simp [restricted, battlefield, untapGO]

theorem exert_expires (g : Game) (ap player id : Nat)
    (turn : seatAllowed (phStep ap g) ap player = true) :
    [(player : Int), (id : Int)] ∉ (phUntap ap g).ext exertTag := by
  simp [phUntap, untapPermanents, expireExert, turn]

end CR.Exert

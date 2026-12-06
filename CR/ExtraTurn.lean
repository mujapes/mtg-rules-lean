import CR.GameInfo
import CR.Leave
import CR.Turn
/-!
# 500.7 extra turns

* 500.7 an effect may give a player an extra turn: it is added directly after this turn;
        if several are created, the most recently created is taken first (a stack, LIFO)
* without extra turns, the next turn goes to the next player still in the game (Leave.nextIn)
* an extra turn for a player who has left the game is skipped (800.4a; 800.4h)
-/
namespace CR.Gm
open CR

structure TurnQ where
  extra : List Nat := []      -- players owed extra turns, most recent first

def addExtra (q : TurnQ) (pl : Nat) : TurnQ := { q with extra := pl :: q.extra }

/-- who takes the next turn, and the queue after -/
def nextTurn (pls : List SB.Pl) (cur : Nat) : TurnQ → Nat × TurnQ
  | ⟨[]⟩ => (nextIn pls cur, ⟨[]⟩)
  | ⟨p :: ps⟩ => if isIn pls p then (p, ⟨ps⟩) else nextTurn pls cur ⟨ps⟩

/-! ## Theorems -/

theorem no_extra_normal (pls : List SB.Pl) (cur : Nat) : nextTurn pls cur ⟨[]⟩ = (nextIn pls cur, ⟨[]⟩) := by
  simp [nextTurn]

/-- 500.7: the most recently created extra turn is taken first -/
theorem extra_lifo (pls : List SB.Pl) (cur : Nat) (q : TurnQ) (pl : Nat) (h : isIn pls pl = true) :
    nextTurn pls cur (addExtra q pl) = (pl, q) := by
  simp [addExtra, nextTurn, h]

/-- extra turns of players who left are skipped -/
theorem extra_left_skipped (pls : List SB.Pl) (cur : Nat) (q : TurnQ) (pl : Nat) (h : isIn pls pl = false) :
    nextTurn pls cur (addExtra q pl) = nextTurn pls cur q := by
  cases q; simp [addExtra, nextTurn, h]

/-- every turn consumes at most... the queue never grows when turns are taken -/
theorem nextTurn_shrinks (pls : List SB.Pl) (cur : Nat) : ∀ (q : TurnQ), (nextTurn pls cur q).2.extra.length ≤ q.extra.length
  | ⟨[]⟩ => by simp [nextTurn]
  | ⟨p :: ps⟩ => by
    simp only [nextTurn]; split
    · simp
    · have := nextTurn_shrinks pls cur ⟨ps⟩; simp at this ⊢; omega

/-- 500.7: several extra turns created together are added one at a time in APNAP order
(`apnap` = the players sorted by Window.rank); so the LAST in APNAP order is taken first. -/
def addAll (q : TurnQ) : List Nat → TurnQ
  | [] => q
  | p :: ps => addAll (addExtra q p) ps

theorem addAll_extra (q : TurnQ) : ∀ ps, (addAll q ps).extra = ps.reverse ++ q.extra
  | [] => rfl
  | p :: ps => by simp [addAll, addAll_extra _ ps, addExtra]

/-- active player A and non-active B both get one: B's (added last) is taken first -/
theorem apnap_last_first (pls : List SB.Pl) (cur : Nat) (q : TurnQ) (a b : Nat) (hb : isIn pls b = true) :
    (nextTurn pls cur (addAll q [a, b])).1 = b := by
  have : addAll q [a, b] = ⟨b :: a :: q.extra⟩ := by cases q; rfl
  rw [this]; simp [nextTurn, hb]

/-! ## in the turn loop: the turn after cleanup comes from the extra-turn stack, else turn order
(skipping players who left) -/

def advanceX (pls : List SB.Pl) (attacked : Bool) (pq : TurnPos × TurnQ) : TurnPos × TurnQ :=
  if pq.1.step = .attackers || pq.1.step = .upkeep || pq.1.step.next.isSome then (advance pls.length attacked pq.1, pq.2)
  else ({ turn := pq.1.turn + 1, active := (nextTurn pls pq.1.active pq.2).1, step := .untap },
        (nextTurn pls pq.1.active pq.2).2)

/-- inside a turn nothing changes about extra turns: steps advance as in Turn.advance -/
theorem advanceX_inside (pls a) (pq : TurnPos × TurnQ) (s' : Step) (hs : pq.1.step.next = some s')
    (ha : pq.1.step ≠ .attackers) (hu : pq.1.step ≠ .upkeep) :
    advanceX pls a pq = (advance pls.length a pq.1, pq.2) := by
  simp [advanceX, hs]

/-- 500.7 in the loop: after cleanup, an owed extra turn of a player still in is the next turn -/
theorem advanceX_extra (pls a) (p : TurnPos) (q : TurnQ) (pl : Nat) (hs : p.step.next = none)
    (ha : p.step ≠ .attackers) (hu : p.step ≠ .upkeep) (hin : isIn pls pl = true) :
    (advanceX pls a (p, addExtra q pl)).1.active = pl ∧ (advanceX pls a (p, addExtra q pl)).2 = q := by
  simp [advanceX, hs, ha, hu, extra_lifo pls p.active q pl hin]

end CR.Gm

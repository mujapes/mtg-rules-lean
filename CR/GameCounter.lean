import CR.GameCards
import CR.GameProtect
/-!
# 701.6 counter a spell or ability, on the game with its stack

* 701.6a countering = cancel it, remove it from the stack; it does not resolve and none
         of its effects happen. A countered spell card goes to its owner's graveyard
         (a new object, 400.7, one zone event); an ability or copy just leaves (no card).
* a target no longer on the stack = nothing happens
Stack entries are (stack object id, ability index) as in GameWin.WG.
-/
namespace CR.Gm
open CR

def onStackCard (g : Game) (sid : Nat) : Bool := g.objs.any fun o => o.p.id == sid && o.zone == .stack

def counter (w : WG) (sid : Nat) : WG :=
  if !(w.stack.any (·.1 == sid)) then w else
  { w with stack := w.stack.filter (·.1 != sid),
           g := moveFirst (fun o => o.p.id == sid && o.zone == .stack) .graveyard w.g }

/-! ## Theorems (all states) -/

/-- 701.6a: after countering, the spell/ability is no longer on the stack. -/
theorem counter_gone (w : WG) (sid : Nat) : ∀ e ∈ (counter w sid).stack, e.1 ≠ sid := by
  intro e he; unfold counter at he; split at he
  · rename_i h; intro hc; subst hc; simp at h; exact h e.1 e.2 he rfl
  · simp [List.mem_filter] at he; exact he.2

/-- countering touches nothing else on the stack: the rest stays, in order. -/
theorem counter_keeps_rest (w : WG) (sid : Nat) (h : w.stack.any (·.1 == sid) = true) :
    (counter w sid).stack = w.stack.filter (·.1 != sid) := by
  simp [counter, h]

/-- nothing there to counter: nothing happens. -/
theorem counter_absent (w : WG) (sid : Nat) (h : w.stack.any (·.1 == sid) = false) : counter w sid = w := by
  simp [counter, h]

/-- 400.7: countering never changes how many objects exist (the card moves, abilities have none). -/
theorem counter_count (w : WG) (sid : Nat) : (counter w sid).g.objs.length = w.g.objs.length := by
  unfold counter; split
  · rfl
  · exact moveFirst_count _ _ _

/-- the pending-trigger queue is untouched by countering. -/
theorem counter_pend (w : WG) (sid : Nat) : (counter w sid).pend = w.pend := by
  unfold counter; split <;> rfl

/-- 702.21a ward's effect on the real game: unpaid = counter (701.6) on WG. -/
def wardW (paid : Bool) (w : WG) (sid : Nat) : WG := if paid then w else counter w sid

theorem wardW_paid (w : WG) (sid : Nat) : wardW true w sid = w := rfl

/-- the abstract stack model (GameProtect.wardResolve) agrees with the game version. -/
theorem wardW_agrees (paid : Bool) (w : WG) (sid : Nat) :
    (wardW paid w sid).stack = wardResolve paid w.stack sid := by
  cases paid
  · simp only [wardW, wardResolve, if_neg (by decide : ¬ false = true)]
    unfold counter; split
    · rename_i h; simp at h
      symm; apply List.filter_eq_self.mpr; intro e he; simpa using h e.1 e.2 he
    · rfl
  · rfl

end CR.Gm

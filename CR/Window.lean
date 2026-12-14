/-!
# CR 117.5 / 704.3 / 603.3 / 101.4 — what happens before a player gets priority

117.5: each time a player would receive priority, the game first performs all
state-based actions as a single event (704.3), repeating until none apply; then
triggered abilities that have triggered are put on the stack (603.3), active
player's first, then each other player in turn order (101.4, 603.3b); then the whole
check repeats; only then does the player receive priority.

The state type and the concrete SBAs are parameters. Two facts from 704 are the
only assumptions: a state-based action that changes something makes a measurable
step toward "nothing left to do" (every SBA moves an object off the battlefield, a
player out of the game, or removes counters/damage-marked conditions), and when no
SBA applies, checking changes nothing.
-/

namespace CR

/-- A system of state-based actions over game states `σ` (704). -/
structure SBASys (σ : Type) where
  sba     : σ → σ          -- perform all applicable SBAs simultaneously (704.3)
  applies : σ → Bool       -- some SBA applies
  μ       : σ → Nat        -- progress measure
  dec     : ∀ s, applies s = true → μ (sba s) < μ s
  idle    : ∀ s, applies s = false → sba s = s

variable {σ : Type}

/-- 704.3: repeat state-based actions until none apply. Terminates by the measure. -/
def sbaFix (W : SBASys σ) (s : σ) : σ :=
  if h : W.applies s = true then sbaFix W (W.sba s) else s
termination_by W.μ s
decreasing_by exact W.dec s h

/-- After `sbaFix`, no state-based action applies. -/
theorem sbaFix_done (W : SBASys σ) (s : σ) : W.applies (sbaFix W s) = false := by
  induction s using sbaFix.induct (W := W) with
  | case1 s h ih => rw [sbaFix]; simp [h]; exact ih
  | case2 s h => rw [sbaFix]; simp [h]

/-- ... hence checking again changes nothing: the result is a fixpoint. -/
theorem sbaFix_stable (W : SBASys σ) (s : σ) : W.sba (sbaFix W s) = sbaFix W s :=
  W.idle _ (sbaFix_done W s)

/-- Running the check on a state where nothing applies is the identity. -/
theorem sbaFix_idle (W : SBASys σ) (s : σ) (h : W.applies s = false) : sbaFix W s = s := by
  rw [sbaFix]; simp [h]

/-! ## Putting triggered abilities on the stack (603.3b, 101.4) -/

/-- A waiting triggered ability: its controller's seat and a payload. -/
structure Waiting (τ : Type) where
  ctrl : Nat
  ab   : τ

/-- APNAP rank of a seat: 0 for the active player, then turn order (101.4). -/
def rank (n active p : Nat) : Nat := (p + n - active) % n

/-- Group by APNAP rank, active player first. Within one player's group the order
is that player's choice (603.3b): the input order (stable sort, own_order_kept). -/
def orderWaiting {τ : Type} (key : Nat → Nat) (ws : List (Waiting τ)) : List (Waiting τ) :=
  ws.mergeSort fun a b => key a.ctrl ≤ key b.ctrl

def apnap {τ : Type} (n active : Nat) (ws : List (Waiting τ)) : List (Waiting τ) :=
  orderWaiting (rank n active) ws

/-- 603.3b: put them on the stack one at a time in APNAP order, so the active
player's abilities go on first and end up lowest (resolve last). -/
def putWaiting {τ : Type} (key : Nat → Nat) (ws : List (Waiting τ)) (stack : List τ) : List τ :=
  (orderWaiting key ws).foldl (fun st w => w.ab :: st) stack

def putAll {τ : Type} (n active : Nat) (ws : List (Waiting τ)) (stack : List τ) : List τ :=
  (apnap n active ws).foldl (fun st w => w.ab :: st) stack

/-- Nothing is lost or invented: APNAP ordering is a permutation of the waiting abilities. -/
theorem apnap_perm {τ : Type} (n active : Nat) (ws : List (Waiting τ)) :
    (apnap n active ws).Perm ws := by
  unfold apnap orderWaiting; exact List.mergeSort_perm _ _

/-- 101.4: the result is in APNAP order (ranks never decrease). -/
theorem apnap_sorted {τ : Type} (n active : Nat) (ws : List (Waiting τ)) :
    (apnap n active ws).Pairwise fun a b => rank n active a.ctrl ≤ rank n active b.ctrl := by
  unfold apnap orderWaiting
  have h := List.pairwise_mergeSort (le := fun (a b : Waiting τ) => decide (rank n active a.ctrl ≤ rank n active b.ctrl))
    (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) ws
  exact h.imp (fun hab => by simpa using hab)

/-- putting abilities only pushes: the old stack is still underneath, untouched. -/
theorem putWaiting_keeps {τ : Type} (key : Nat → Nat) (ws : List (Waiting τ)) (stack : List τ) :
    ∃ top, putWaiting key ws stack = top ++ stack := by
  unfold putWaiting
  generalize orderWaiting key ws = l
  induction l generalizing stack with
  | nil => exact ⟨[], by simp⟩
  | cons w t ih =>
    simp only [List.foldl_cons]
    obtain ⟨top, h⟩ := ih (w.ab :: stack)
    exact ⟨top ++ [w.ab], by simp [h]⟩

theorem putAll_keeps {τ : Type} (n active : Nat) (ws : List (Waiting τ)) (stack : List τ) :
    ∃ top, putAll n active ws stack = top ++ stack :=
  putWaiting_keeps (rank n active) ws stack

/-- 117.5: the full check before priority. Trigger *waiting* comes from events the
SBAs produced (`pend`), and putting abilities on the stack does not itself make an
SBA apply (`putIdle`) — so one round reaches the state 117.5 requires. -/
structure WinSys (σ τ : Type) extends SBASys σ where
  orderKey : σ → Nat → Nat → Nat → Nat := fun _ => rank
  pend     : σ → List (Waiting τ)
  stackOf  : σ → List τ
  withStack : σ → List τ → σ        -- set the stack, clear waiting abilities
  pend_clear : ∀ s st, pend (withStack s st) = []
  putIdle  : ∀ s st, applies s = false → applies (withStack s st) = false

def window {τ : Type} (W : WinSys σ τ) (n active : Nat) (s : σ) : σ :=
  let s1 := sbaFix W.toSBASys s
  W.withStack s1 (putWaiting (W.orderKey s1 n active) (W.pend s1) (W.stackOf s1))

/-- 117.5 satisfied: after the window, no SBA applies and no triggered ability is left
waiting — the player may now receive priority. -/
theorem window_ready {τ : Type} (W : WinSys σ τ) (n active : Nat) (s : σ) :
    W.applies (window W n active s) = false ∧ W.pend (window W n active s) = [] := by
  unfold window
  exact ⟨W.putIdle _ _ (sbaFix_done _ _), W.pend_clear _ _⟩

/-- 603.3b: a player's own triggers keep the order that player chose (the input order):
the APNAP sort is stable, so each player's abilities appear in apnap in their chosen order.
Any choice of order is expressed by supplying `ws` in that order. -/
theorem own_order_kept {τ : Type} (n active p : Nat) (ws : List (Waiting τ)) :
    (ws.filter fun w => w.ctrl == p).Sublist (apnap n active ws) := by
  unfold apnap orderWaiting
  apply List.sublist_mergeSort
  · intro a b c hab hbc; simp at *; omega
  · intro a b; simp; omega
  · apply List.Pairwise.imp_of_mem (R := fun _ _ => True)
    · intro a b ha hb _
      simp only [List.mem_filter, beq_iff_eq] at ha hb
      simp [ha.2, hb.2]
    · exact List.Pairwise.imp (fun _ => trivial) (List.pairwise_of_forall (fun _ _ => trivial))
  · exact List.filter_sublist

end CR

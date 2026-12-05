/-!
# Loops — CR 104.4b + MTR 4.4 (judge material fills the CR hole)

* 104.4b  a loop of mandatory actions with no way to stop = the game is a draw;
          a loop with an optional action is not a draw
* MTR 4.4 players in turn order each choose a number of iterations (or "no action" /
          "continue indefinitely"); all decline = draw; otherwise the game advances the
          LOWEST number chosen and the player who chose it acts (receives priority)

Ties (two players choose the same lowest number): MTR is silent; we take the earliest in
turn order (own judgement, HOLES-FILLED.md).
Cleanup.lean's unbounded 514.3a repeat is a mandatory loop -> 104.4b draw.
-/
namespace CR

inductive LoopEnd where
  | draw
  | stop (iters : Nat) (actor : Nat)   -- advance `iters`, then player index `actor` acts
deriving DecidableEq, Repr

/-- choices in turn order: `none` = no action / continue indefinitely. -/
def resolveLoop : List (Option Nat) → LoopEnd :=
  go 0 none
where
  go (i : Nat) (best : Option (Nat × Nat)) : List (Option Nat) → LoopEnd
    | [] => match best with
      | none => .draw
      | some (k, p) => .stop k p
    | none :: cs => go (i+1) best cs
    | some k :: cs => match best with
      | some (b, _) => if b ≤ k then go (i+1) best cs else go (i+1) (some (k, i)) cs
      | none => go (i+1) (some (k, i)) cs

/-! ## Theorems (all choice lists) -/

theorem go_draw_iff (i : Nat) (cs : List (Option Nat)) :
    resolveLoop.go i none cs = .draw ↔ ∀ c ∈ cs, c = none := by
  induction cs generalizing i with
  | nil => simp [resolveLoop.go]
  | cons c cs ih =>
    cases c with
    | none => simp [resolveLoop.go, ih]
    | some k =>
      simp only [resolveLoop.go, List.mem_cons, forall_eq_or_imp, reduceCtorEq, false_and, iff_false]
      intro h
      -- once a best exists, the result is never a draw
      have : ∀ j b cs', resolveLoop.go j (some b) cs' ≠ .draw := by
        intro j b cs'
        induction cs' generalizing j b with
        | nil => simp [resolveLoop.go]
        | cons d ds ih2 =>
          cases d with
          | none => simpa [resolveLoop.go] using ih2 (j+1) b
          | some m =>
            simp only [resolveLoop.go]; split
            · exact ih2 _ _
            · exact ih2 _ _
      exact this _ _ _ h

/-- 104.4b / MTR 4.4: the game is a draw exactly when every player declines. -/
theorem draw_iff (cs : List (Option Nat)) : resolveLoop cs = .draw ↔ ∀ c ∈ cs, c = none :=
  go_draw_iff 0 cs

theorem go_min (i : Nat) (cs : List (Option Nat)) (best : Option (Nat × Nat)) (k p : Nat)
    (h : resolveLoop.go i best cs = .stop k p) :
    (∀ c ∈ cs, ∀ m, c = some m → k ≤ m) ∧ (∀ b q, best = some (b, q) → k ≤ b) := by
  induction cs generalizing i best with
  | nil =>
    simp only [resolveLoop.go] at h; split at h
    · cases h
    · cases h; simp
  | cons c cs ih =>
    cases c with
    | none =>
      have := ih _ _ h; simp only [resolveLoop.go] at h
      refine ⟨?_, this.2⟩
      intro c hc m hm; simp at hc; rcases hc with rfl | hc
      · cases hm
      · exact this.1 c hc m hm
    | some x =>
      simp only [resolveLoop.go] at h
      split at h
      · rename_i b q
        split at h
        · have := ih _ _ h
          refine ⟨?_, fun b' q' e => by cases e; exact this.2 b q rfl⟩
          intro c hc m hm; simp at hc; rcases hc with rfl | hc
          · cases hm; have := this.2 b q rfl; omega
          · exact this.1 c hc m hm
        · have := ih _ _ h
          have hk := this.2 x i rfl
          refine ⟨?_, fun b' q' e => by cases e; omega⟩
          intro c hc m hm; simp at hc; rcases hc with rfl | hc
          · cases hm; exact hk
          · exact this.1 c hc m hm
      · have := ih _ _ h
        refine ⟨?_, fun _ _ e => by cases e⟩
        intro c hc m hm; simp at hc; rcases hc with rfl | hc
        · cases hm; exact this.2 x i rfl
        · exact this.1 c hc m hm

/-- MTR 4.4: the game advances no further than ANY player asked (the lowest number). -/
theorem stops_at_lowest (cs : List (Option Nat)) (k p : Nat) (h : resolveLoop cs = .stop k p) :
    ∀ c ∈ cs, ∀ m, c = some m → k ≤ m :=
  (go_min 0 cs none k p h).1

end CR

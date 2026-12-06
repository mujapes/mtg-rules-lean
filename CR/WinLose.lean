/-!
# GAP 17: 104.2a (last one standing wins) vs 104.3f (win+lose at once = lose) vs 104.4a (all lose = draw)
Our rule: losses in one simultaneous batch are applied FIRST (104.3f); 104.2a is then read on the
players still in the game. So a player who loses in the batch where their last opponent leaves
does not win; if nobody remains, the game is a draw (104.4a).
-/
namespace CR.WinLose

inductive Out where | win (p : Nat) | draw | going
deriving DecidableEq

/-- ps = players in game, lose = losing simultaneously, altWin = would win by an effect now -/
def settle (ps : List Nat) (lose altWin : Nat → Bool) : Out × List Nat :=
  let rest := ps.filter (fun p => !lose p)
  match rest with
  | [] => (.draw, [])
  | [p] => (.win p, [p])
  | _ => match rest.find? altWin with
    | some p => (.win p, rest)
    | none => (.going, rest)

/-- any winner is still in the game after the batch -/
theorem winner_remains (ps lose altWin q) (e : (settle ps lose altWin).1 = .win q) :
    q ∈ ps.filter (fun p => !lose p) := by
  unfold settle at e
  generalize ps.filter (fun p => !lose p) = rest at e ⊢
  match rest, e with
  | [p], e => simp at e; simp [e]
  | a :: b :: t, e =>
    simp only at e; split at e
    · next q' hf => simp at e; subst e; exact List.mem_of_find?_eq_some hf
    · simp at e

/-- 104.3f: nobody who loses in the batch wins -/
theorem loser_never_wins (ps lose altWin p) (h : lose p = true) : (settle ps lose altWin).1 ≠ .win p := by
  intro e; have := winner_remains ps lose altWin p e; simp [List.mem_filter, h] at this

/-- 104.4a: all remaining players lose at once -> draw -/
theorem all_lose_draw (ps lose altWin) (h : ∀ p ∈ ps, lose p = true) : (settle ps lose altWin).1 = .draw := by
  have : ps.filter (fun p => !lose p) = [] := List.filter_eq_nil_iff.mpr (by intro p hp; simp [h p hp])
  simp [settle, this]

/-- 104.2a: the last one standing wins even with no win effect -/
theorem last_standing (ps lose altWin p) (h : ps.filter (fun q => !lose q) = [p]) :
    (settle ps lose altWin).1 = .win p := by simp [settle, h]
end CR.WinLose

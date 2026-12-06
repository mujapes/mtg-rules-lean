/-!
# GAP 229 (702.192a): Paradigm needs a game-long, per-player log of resolved spell NAMES
General rule: one append-only history of resolution events (player, name);
every "you've resolved a spell named X this game" query is a filter over it.
-/
namespace CR.NameLog

structure Ev where
  player : Nat
  name : String

abbrev Log := List Ev

def resolve (l : Log) (p : Nat) (n : String) : Log := l ++ [⟨p, n⟩]

def hasResolved (l : Log) (p : Nat) (n : String) : Bool :=
  l.any (fun e => e.player == p && e.name == n)

/-- once true, stays true for the rest of the game (append-only) -/
theorem monotone (l : Log) (p q : Nat) (n m : String) :
    hasResolved l p n = true → hasResolved (resolve l q m) p n = true := by
  intro h; simp [hasResolved, resolve, List.any_append] at *; exact Or.inl h

/-- the resolver's own query is true right after resolving -/
theorem self_seen (l : Log) (p : Nat) (n : String) : hasResolved (resolve l p n) p n = true := by
  simp [hasResolved, resolve, List.any_append]

end CR.NameLog

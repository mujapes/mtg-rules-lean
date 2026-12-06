/-!
# GAP 165 (702.37e): turn-up cost = morph cost of the HYPOTHETICAL face-up view (layers applied
to the face-up characteristics) computed without changing the game.
# GAP 166 (702.38a): amplify may reveal only cards NOT entering in the same batch.
# GAP 167 (702.40a): storm copies = spells cast this turn before it (all players), read at trigger.
# GAP 168 (702.42b): entwine: chosen modes resolve in PRINTED order.
# GAP 169 (702.43a): modular moves the counters it had as LAST KNOWN (death snapshot).
# GAP 170 (702.44a): sunburst = number of distinct colors among mana spent (all cost parts).
-/
namespace CR.KwRecords2

-- 165: a view function; computing it returns a value and leaves the game unchanged
def peek {G V : Type} (view : G → V) (g : G) : V × G := (view g, g)
theorem peek_pure {G V : Type} (view : G → V) (g : G) : (peek view g).2 = g := rfl

-- 166
def amplifyPool (hand batch : List Nat) : List Nat := hand.filter (fun c => !batch.contains c)
theorem amplify_excludes (hand batch : List Nat) (c : Nat) (h : c ∈ batch) : c ∉ amplifyPool hand batch := by
  simp [amplifyPool, h]

-- 167: cast log is ordered; storm's own index i
def stormCount (castIdx : Nat) : Nat := castIdx       -- number of earlier casts this turn
theorem storm_first : stormCount 0 = 0 := rfl

-- 168
def entwineOrder (chosen : List Nat) (printed : List Nat) : List Nat := printed.filter (chosen.contains ·)
theorem entwine_printed : entwineOrder [2, 1] [1, 2, 3] = [1, 2] := rfl
theorem entwine_sublist (c p : List Nat) : (entwineOrder c p).Sublist p := List.filter_sublist

-- 169
def modular (lkiCounters _nowCounters : Nat) : Nat := lkiCounters
theorem modular_lki (a b : Nat) : modular a b = a := rfl

-- 170
def sunburst (spent : List Nat) : Nat := spent.eraseDups.length   -- colors as 0..4, colorless excluded upstream
theorem sunburst_dupes : sunburst [0, 0, 1] = 2 := by decide
end CR.KwRecords2

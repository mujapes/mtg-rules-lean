/-!
# GAP 106 (701.23f): a partial-zone search (Aven Mindcensor) is still a search of the whole zone
for triggers and "then shuffle" (literal): the search EVENT names the zone, the view is a subset.
# GAP 107 (701.23h): several search instructions before one shuffle = ONE search event.
# GAP 108 (701.24b/g): constrained shuffle = random permutation of the non-fixed positions only;
fixed cards keep their position, excluded (found) cards are not in the zone being shuffled.
-/
namespace CR.SearchShuffle

/-- number of search EVENTS produced by a run of search instructions before one shuffle -/
def searchEvents (instrs : Nat) : Nat := if instrs = 0 then 0 else 1

theorem merged : searchEvents 3 = 1 := rfl

/-- constrained shuffle: positions marked fixed keep their card -/
def applyShuffle (cards : List Nat) (fixed : List Bool) (perm : List Nat → List Nat) : List Nat :=
  let movable := (cards.zip fixed).filterMap (fun (c, f) => if f then none else some c)
  let shuffled := perm movable
  let rec fill : List (Nat × Bool) → List Nat → List Nat
    | [], _ => []
    | (c, true) :: rest, s => c :: fill rest s
    | (_, false) :: rest, s :: ss => s :: fill rest ss
    | (c, false) :: rest, [] => c :: fill rest []
  fill (cards.zip fixed) shuffled

/-- top card fixed, the rest reversed by the "random" permutation -/
theorem fixed_stays : applyShuffle [1, 2, 3] [true, false, false] List.reverse = [1, 3, 2] := rfl

end CR.SearchShuffle

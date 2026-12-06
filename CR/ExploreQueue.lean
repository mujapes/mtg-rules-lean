/-!
# GAP 123 (701.44d): several permanents explore at once -> they explore one at a time in an order
the controller chooses (each reveals the next library card, so order decides who gets what).
Model: reveal results already assigned per position; dependence of later reveals on earlier
choices (land to hand vs graveyard) is NOT modelled.
A permanent that left before its turn still explores (uses LKI; no counter is put on it).
-/
namespace CR.ExploreQueue

structure Ex where
  present : Bool
  counters : Nat
  deriving DecidableEq

/-- reveal results in order: true = nonland (counter), false = land (to hand) -/
def exploreAll (perms : List Ex) (reveals : List Bool) : List Ex :=
  (perms.zip reveals).map fun (p, nonland) =>
    if nonland && p.present then { p with counters := p.counters + 1 } else p

theorem assignment_matters :
    exploreAll [⟨true, 0⟩, ⟨true, 0⟩] [true, false] ≠ exploreAll [⟨true, 0⟩, ⟨true, 0⟩] [false, true] := by
  decide

theorem gone_no_counter : exploreAll [⟨false, 0⟩] [true] = [⟨false, 0⟩] := rfl

end CR.ExploreQueue

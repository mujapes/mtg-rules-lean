/-!
# GAP 175 (702.50a-b): epic: for the rest of the game you can't cast spells; at each of your
upkeeps copy THE SPELL (snapshot taken at resolution, incl. its choices; new targets allowed).
# GAP 186 (702.65b, 701.12b): aura swap = exchange; all-or-nothing: if either part can't happen
(aura not on battlefield, card not in hand, card not owned... ) nothing moves.
# GAP 198 (702.86a, 506.2): annihilator's "defending player" = the player that creature attacks
(or the controller/protector of what it attacks).
-/
namespace CR.EpicSwapAnnih

-- 175: game flag + snapshot; copies use the snapshot no matter what happened to the card
structure St (S : Type) where
  noCast : Bool
  snap : Option S
def epicResolve {S} (_st : St S) (s : S) : St S := ⟨true, some s⟩
def upkeepCopy {S} (st : St S) : Option S := st.snap
theorem epic_locks {S} (st : St S) (s : S) : (epicResolve st s).noCast = true := rfl
theorem epic_copy_snapshot {S} (st : St S) (s : S) : upkeepCopy (epicResolve st s) = some s := rfl

-- 186: zones (onBf aura) (inHand aura card) ; exchange both or neither
def swap (auraOnBf cardInHand ownedByYou : Bool) (bf hand : List Nat) (a c : Nat) : List Nat × List Nat :=
  if auraOnBf && cardInHand && ownedByYou then (c :: bf.erase a, a :: hand.erase c) else (bf, hand)
theorem swap_all_or_nothing (x y z : Bool) (bf hand a c) (h : (x && y && z) = false) :
    swap x y z bf hand a c = (bf, hand) := by simp [swap, h]
theorem swap_both_move (bf hand a c) : swap true true true bf hand a c = (c :: bf.erase a, a :: hand.erase c) := rfl

-- 198: attack map creature -> attacked thing; owner map thing -> player
def defending (atk : Nat → Nat) (ctrlOrProt : Nat → Nat) (c : Nat) : Nat := ctrlOrProt (atk c)
example : defending (fun c => c + 10) (fun t => t / 10) 5 = 1 := rfl

end CR.EpicSwapAnnih

/-!
# GAP 159 (702.29f): typecycling IS cycling: family query (as hexproof, CR/HexproofFamily).
# GAP 160 (702.30a): echo triggers iff the permanent came under your control at/after the start
of your last upkeep: per-permanent controlSince stamp vs per-player lastUpkeep stamp.
# GAP 161 (702.33d-f): kicker record = list of kicker ids paid (with multiplicity), stored on the
spell and copied to the permanent it becomes.
# GAP 162 (702.34a): flashback: ANY stack-leave destination is replaced by exile.
# GAP 163 (702.35a): madness: discard happens (discard event emitted), destination replaced to exile.
# GAP 164 (702.37c): casting face down: all casting checks read the face-down characteristics.
-/
namespace CR.KwRecords

-- 159
inductive Cyc | plain | typed (t : String)
def isCycling : Cyc → Bool := fun _ => true
theorem typecycling_is_cycling (t : String) : isCycling (.typed t) = true := rfl

-- 160
def echoDue (controlSince lastUpkeepStart : Nat) : Bool := decide (lastUpkeepStart ≤ controlSince)
theorem echo_old (cs lu : Nat) (h : cs < lu) : echoDue cs lu = false := by simp [echoDue]; omega
theorem echo_new (cs lu : Nat) (h : lu ≤ cs) : echoDue cs lu = true := by simp [echoDue]; omega

-- 161
structure Spell where kicks : List Nat
structure Perm where kicks : List Nat
def resolveToPerm (s : Spell) : Perm := ⟨s.kicks⟩
def kickedBy (k : List Nat) (which : Nat) : Nat := k.count which
theorem kick_carried (s : Spell) (w : Nat) : kickedBy (resolveToPerm s).kicks w = kickedBy s.kicks w := rfl

-- 162
inductive Zone | gy | hand | library | exile | battlefield deriving DecidableEq
def leaveStack (flashback : Bool) (dest : Zone) : Zone := if flashback then .exile else dest
theorem flashback_exiles (d : Zone) : leaveStack true d = .exile := rfl

-- 163
def discardMad (madness : Bool) : List String × Zone :=
  (["discard"], if madness then .exile else .gy)
theorem madness_still_discards (m : Bool) : "discard" ∈ (discardMad m).1 := by simp [discardMad]
theorem madness_exile : (discardMad true).2 = .exile := rfl

-- 164
structure Ch where
  name : String
  colors : List String
  types : List String
  mv : Nat
def faceDown : Ch := ⟨"", [], ["Creature"], 0⟩
def castView (fd : Bool) (real : Ch) : Ch := if fd then faceDown else real
theorem fd_checks_see_morph (c : Ch) : castView true c = faceDown := rfl

end CR.KwRecords

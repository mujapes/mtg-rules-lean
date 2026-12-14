import CR.GameCast
/-!
# 601.2i "becomes cast" event, and cast triggers (603.2; 702.108 prowess as the example family)

A spell becomes cast when the last step of 601.2 finishes; "whenever you cast" abilities
trigger then. castE = GameCast.cast plus that event when the cast happened.
-/
namespace CR.Gm
open CR

/-- Record a new spell after the cast's costs and choices have been applied.
This works for cards cast from any zone and for face-down spells. -/
def completedSpellEvents (before after : CS) (player : Nat) : List Event :=
  match after.ps.s.stack with
  | (spell, 0) :: rest =>
    if rest = before.ps.s.stack then
      let g := after.ps.s.g
      ((g.objs.find? (fun o => o.p.id == spell && o.zone == .stack)).map
        (fun o => Event.cast spell (l1 g o.p).name player)).toList
    else []
  | _ => []

theorem completedSpellEvents_success (before after : CS) (player spell : Nat) (o : GO)
    (pushed : after.ps.s.stack = (spell, 0) :: before.ps.s.stack)
    (found : after.ps.s.g.objs.find? (fun x => x.p.id == spell && x.zone == .stack) = some o) :
    completedSpellEvents before after player = [.cast spell (l1 after.ps.s.g o.p).name player] := by
  simp [completedSpellEvents, pushed, found]

/-- A completed face-down cast exposes no printed name, even if the
card held different copiable values before the face-down profile applied. -/
theorem completedSpellEvents_faceDown (before after : CS) (player spell : Nat) (o : GO)
    (pushed : after.ps.s.stack = (spell, 0) :: before.ps.s.stack)
    (found : after.ps.s.g.objs.find? (fun x => x.p.id == spell && x.zone == .stack) = some o)
    (profile : Nat × (Int × Int) × Nat)
    (faceDown : after.ps.s.g.down.find? (·.1 == o.p.id) = some profile) :
    completedSpellEvents before after player = [.cast spell 0 player] := by
  rw [completedSpellEvents_success _ _ _ _ o pushed found]
  have tested := List.find?_some faceDown
  have marked : after.ps.s.g.down.any (·.1 == o.p.id) = true :=
    List.any_eq_true.mpr ⟨profile, List.mem_of_find?_eq_some faceDown, tested⟩
  simp [l1, l1Hit, marked, fdP, faceDown]

theorem completedSpellEvents_no_push (before after : CS) (player : Nat)
    (length : after.ps.s.stack.length = before.ps.s.stack.length) :
    completedSpellEvents before after player = [] := by
  unfold completedSpellEvents
  split
  · next spell rest shape =>
    split
    · simp_all
    · rfl
  · rfl

theorem completedSpellEvents_onlyCast (before after : CS) (player : Nat) (event : Event)
    (mem : event ∈ completedSpellEvents before after player) :
    ∃ spell name, event = .cast spell name player := by
  unfold completedSpellEvents at mem
  split at mem
  · split at mem
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at mem
      obtain ⟨_, _, rfl⟩ := mem
      exact ⟨_, _, rfl⟩
    · simp at mem
  · simp at mem

def castE (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) : CS :=
  let c' := cast cost sorc m c pl i
  { c' with ps := { c'.ps with s := { c'.ps.s with g :=
      { c'.ps.s.g with evs := c'.ps.s.g.evs ++ completedSpellEvents c c' pl } } } }

/-- "whenever you cast a [quality] spell": the event's caster is this object's controller
and the card satisfies `q` (e.g. noncreature for prowess 702.108a). -/
def youCast (q : Nat → Bool) : GPat := fun o e =>
  match e with
  | .cast _ n c => c == o.p.ctrl && q n
  | _ => false

/-- 702.108a prowess = youCast (not a creature card) on the creature itself. -/
def prowess (isCreature : Nat → Bool) : GPat := youCast fun n => !isCreature n

theorem prowess_fires (isC : Nat → Bool) (o : GO) (s n : Nat) (h : isC n = false) :
    prowess isC o (.cast s n o.p.ctrl) = true := by simp [prowess, youCast, h]

theorem prowess_creature_quiet (isC : Nat → Bool) (o : GO) (s n c : Nat) (h : isC n = true) :
    prowess isC o (.cast s n c) = false := by simp [prowess, youCast, h]

theorem youCast_opponent_quiet (q : Nat → Bool) (o : GO) (s n c : Nat) (h : c ≠ o.p.ctrl) :
    youCast q o (.cast s n c) = false := by simp [youCast, h]

/-- a cast that did not happen emits no cast event (casting unchanged). -/
theorem castE_none (cost sorc m) (c : CS) (pl i : Nat)
    (h : (cast cost sorc m c pl i).ps.s.stack.length = c.ps.s.stack.length) :
    castE cost sorc m c pl i = cast cost sorc m c pl i := by
  dsimp only [castE]
  rw [completedSpellEvents_no_push _ _ _ h, List.append_nil]

end CR.Gm

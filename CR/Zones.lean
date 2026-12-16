/-!
# CR 400 — Zones, objects, and zone-change events

* 400.1  zones: library, hand, battlefield, graveyard, stack, exile, command (408)
* 400.7  an object that moves from one zone to another becomes a new object with no
         memory of or relation to its previous existence (exceptions 400.7a-m are
         *look-back* rules handled by triggers/resolution, not by keeping the object)
* 603.6a/603.10  zone changes are events; triggers read them (see Triggers.lean)

The state keeps objects in a list with a fresh-id counter. Every move emits an event.
-/

namespace CR

inductive Zone where
  | library | hand | battlefield | graveyard | stack | exile | command   -- 408 command zone
  | outside   -- 400.11: outside the game (sideboard, Lessons, wishes); Game.outside holds these cards
  | phased    -- 702.26b/d (R32, GAPS 318): the PHASED-OUT status of a permanent (not a zone change in the rules' sense: same object, no zone event; CR/Phasing). A core constructor on purpose: every reader of the battlefield must not see it, which no extension point can give
  | ante      -- 407: optional ante zone
deriving DecidableEq, Repr

structure Obj where
  id       : Nat
  card     : Nat          -- which card/token definition (characteristics live there, 613)
  zone     : Zone
  owner    : Nat
  ctrl     : Nat
  tapped   : Bool := false
  damage   : Nat := 0
  counters : Nat := 0
deriving DecidableEq, Repr

structure St where
  objs  : List Obj
  fresh : Nat               -- every id in use is below `fresh`
deriving Repr

/-- Events emitted by game actions (only zone changes so far; damage/life/etc. follow). -/
inductive Ev where
  | moved (old new : Nat) (frm to : Zone)
deriving DecidableEq, Repr

def St.find (s : St) (i : Nat) : Option Obj := s.objs.find? (·.id == i)

def St.Valid (s : St) : Prop := ∀ o ∈ s.objs, o.id < s.fresh

/-- 400.7: moving `i` to `to` removes it and creates a new object (fresh id, same card
and owner, controller reset to owner (110.2), status/damage/counters gone). -/
def move (s : St) (i : Nat) (to : Zone) : St × List Ev :=
  match s.find i with
  | none => (s, [])
  | some o =>
    let n : Obj := { id := s.fresh, card := o.card, zone := to, owner := o.owner, ctrl := o.owner }
    ({ objs := s.objs.filter (·.id != i) ++ [n], fresh := s.fresh + 1 }, [.moved i s.fresh o.zone to])

/-! ## Theorems (all states) -/

/-- Moving keeps the invariant "all ids below `fresh`". -/
theorem move_valid (s : St) (i : Nat) (z : Zone) (h : s.Valid) : (move s i z).1.Valid := by
  unfold move St.Valid
  split
  · exact h
  · intro o ho
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨hm, _⟩ | rfl
    · exact Nat.lt_succ_of_lt (h o hm)
    · exact Nat.lt_succ_self _

/-- 400.7: the old object no longer exists after it moves. -/
theorem move_old_gone (s : St) (i : Nat) (z : Zone) (o : Obj) (hf : s.find i = some o) (h : s.Valid) :
    (move s i z).1.find i = none := by
  have hi : i < s.fresh := by
    have := List.find?_some hf; have hm := List.mem_of_find?_eq_some hf
    simp at this; rw [← this]; exact h o hm
  unfold move; unfold St.find at hf ⊢; rw [hf]
  simp only
  rw [List.find?_eq_none]
  intro x hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨_, hne⟩ | rfl
  · simpa using hne
  · simp; omega

/-- 400.7: the new object is new — its id was never used before (so nothing that
referred to the old object can refer to it). -/
theorem move_new_fresh (s : St) (i : Nat) (z : Zone) (h : s.Valid) :
    ∀ o ∈ s.objs, o.id ≠ s.fresh := fun o ho => Nat.ne_of_lt (h o ho)

theorem filter_split {β : Type} (l : List β) (p : β → Bool) :
    l.length = (l.filter p).length + (l.filter fun x => !p x).length := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [List.filter_cons]; cases p x <;> simp <;> omega

/-- Moving never creates or destroys objects: the count is preserved (or unchanged if
the object does not exist). -/
theorem move_count (s : St) (i : Nat) (z : Zone) (o : Obj) (hf : s.find i = some o) (h : s.Valid)
    (huniq : (s.objs.filter (·.id == i)).length = 1) :
    (move s i z).1.objs.length = s.objs.length := by
  unfold move; rw [hf]; simp only [List.length_append, List.length_singleton]
  have := filter_split s.objs (fun x : Obj => x.id != i)
  have e : (s.objs.filter fun x : Obj => !(x.id != i)).length = 1 := by
    rw [show (fun x : Obj => !(x.id != i)) = (fun x : Obj => x.id == i) from by funext x; simp [bne]]; exact huniq
  omega

/-- Every successful move emits exactly one zone-change event naming both objects and
both zones (603.6a: the event triggers abilities). -/
theorem move_event (s : St) (i : Nat) (z : Zone) (o : Obj) (hf : s.find i = some o) :
    (move s i z).2 = [.moved i s.fresh o.zone z] := by
  unfold move; rw [hf]

end CR

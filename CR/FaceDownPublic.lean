import CR.Visibility
import CR.GameValidP1

/-! Rule 708.6. This public record distinguishes face-down objects using
their current identities and zone order. It carries no underlying face. -/

namespace CR.Visibility
open CR CR.Gm CR.GameValid

structure PublicFaceDown where
  id : Nat
  controller : Nat
  zone : Zone
  attackedLastTurn : Bool

/-- An untap-begin event advances the current list of declared
attackers to the preceding turn. -/
def lastTurnAttackers (g : Game) : List Nat :=
  (g.evs.foldl (fun (previous, current) event =>
    match event with
    | .begin 0 _ => (current, [])
    | .attacks id => (previous, id :: current)
    | _ => (previous, current)) (([], []) : List Nat × List Nat)).1

def publicFaceDownRow (previousAttackers : List Nat) (o : GO) : PublicFaceDown :=
  ⟨o.p.id, o.p.ctrl, o.zone, previousAttackers.contains o.p.id⟩

/-- Identity allocation orders casts and entries. A face change while on the
battlefield changes its timestamp but retains its identity and entry order. -/
def publicFaceDownObjects (g : Game) : List PublicFaceDown :=
  let attackers := lastTurnAttackers g
  ((g.objs.filter fun o => controlledFaceDownVisible g o.p.ctrl o).map
    (publicFaceDownRow attackers)).mergeSort fun a b => decide (a.id ≤ b.id)

theorem face_down_row_present (g : Game) (o : GO)
    (present : o ∈ g.objs) (down : controlledFaceDownVisible g o.p.ctrl o = true) :
    publicFaceDownRow (lastTurnAttackers g) o ∈ publicFaceDownObjects g := by
  unfold publicFaceDownObjects
  exact (List.mergeSort_perm _ _).mem_iff.mpr
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨present, down⟩))

theorem face_down_rows_distinct (g : Game) (valid : Valid₂ g) :
    ((publicFaceDownObjects g).map (·.id)).Nodup := by
  let filtered := g.objs.filter fun o => controlledFaceDownVisible g o.p.ctrl o
  let entries := filtered.map (publicFaceDownRow (lastTurnAttackers g))
  let compare (a b : PublicFaceDown) := decide (a.id ≤ b.id)
  change ((entries.mergeSort compare).map PublicFaceDown.id).Nodup
  apply ((List.mergeSort_perm entries compare).map PublicFaceDown.id).nodup_iff.mpr
  change ((filtered.map _).map PublicFaceDown.id).Nodup
  rw [List.map_map]
  exact valid.sublist (List.Sublist.map _ List.filter_sublist)

theorem face_down_rows_ordered (g : Game) :
    (publicFaceDownObjects g).Pairwise (fun a b => a.id ≤ b.id) := by
  unfold publicFaceDownObjects
  simpa using List.pairwise_mergeSort
    (le := fun (a b : PublicFaceDown) => decide (a.id ≤ b.id))
    (fun _ _ _ ab bc => by simp at ab bc ⊢; omega)
    (fun _ _ => by simp; omega) _

end CR.Visibility

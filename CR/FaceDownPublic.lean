import CR.GameResult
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

/-- A face revealed publicly under 708.9. The old identity identifies
the face-down card even when its destination is hidden. -/
structure PublicFaceDownReveal where
  id : Nat
  owner : Nat
  name : Nat

def publicFaceDownReveal (o : GO) : PublicFaceDownReveal :=
  ⟨o.p.id, o.owner, (o.cvo.getD o.p).name⟩

/-- Read accumulated public receipts emitted by the normal zone-change
window. An id-only receipt has no public face to render. -/
def loggedCardReveals (g : Game) : List PublicFaceDownReveal :=
  (g.ext RevealLoop.revTag).filterMap fun
    | [id, owner, name] => some ⟨id.toNat, owner.toNat, name.toNat⟩
    | _ => none

def mustRevealFaceDown (g : Game) (o : GO) : Bool :=
  controlledFaceDownVisible g o.p.ctrl o ||
    (downNow g o.p.id && o.zone == .phased && o.partOf.isSome)

/-- Zone changes and departures use the game before the event removes
the object. A spell becoming a permanent stays face down. -/
def faceDownRevealsFor (before : Game) : Event → List PublicFaceDownReveal
  | .zone old _ origin destination =>
    if destination != .battlefield &&
        (origin == .battlefield || origin == .stack || origin == .phased) then
      (before.objs.filter fun o => o.p.id == old && o.zone == origin &&
        mustRevealFaceDown before o).map publicFaceDownReveal
    else []
  | .lost player =>
    (before.objs.filter fun o => o.owner == player && mustRevealFaceDown before o).map
      publicFaceDownReveal
  | _ => []

def finalFaceDownReveals (seats : Nat) (state : GameValidAll.FC) : List PublicFaceDownReveal :=
  match GameResult.result seats state with
  | .ongoing => []
  | _ =>
    let g := state.cc.c.ps.s.g
    (g.objs.filter (mustRevealFaceDown g)).map publicFaceDownReveal

theorem face_down_battlefield_departure (g : Game) (o : GO) (new : Nat) (destination : Zone)
    (present : o ∈ g.objs) (origin : o.zone = .battlefield) (leaving : destination ≠ .battlefield)
    (down : downNow g o.p.id = true) :
    publicFaceDownReveal o ∈ faceDownRevealsFor g (.zone o.p.id new .battlefield destination) := by
  simp only [faceDownRevealsFor, bne_iff_ne, beq_self_eq_true, Bool.true_or,
    Bool.and_true, if_pos leaving]
  apply List.mem_map_of_mem
  simp [List.mem_filter, present, mustRevealFaceDown, controlledFaceDownVisible, origin, down]

theorem face_down_resolution_stays_hidden (g : Game) (spell permanent : Nat) :
    faceDownRevealsFor g (.zone spell permanent .stack .battlefield) = [] := rfl

theorem face_down_owner_departure (g : Game) (o : GO)
    (present : o ∈ g.objs) (reveal : mustRevealFaceDown g o = true) :
    publicFaceDownReveal o ∈ faceDownRevealsFor g (.lost o.owner) := by
  apply List.mem_map_of_mem
  simp [present, reveal]

theorem face_down_end_public (seats : Nat) (state : GameValidAll.FC) (o : GO)
    (finished : GameResult.result seats state ≠ .ongoing)
    (present : o ∈ state.cc.c.ps.s.g.objs) (reveal : mustRevealFaceDown state.cc.c.ps.s.g o = true) :
    publicFaceDownReveal o ∈ finalFaceDownReveals seats state := by
  unfold finalFaceDownReveals
  split
  · contradiction
  · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨present, reveal⟩)

end CR.Visibility

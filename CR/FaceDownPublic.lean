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

/-- 712.12: the face-down profile supplies the copiable name,
colour, types, subtypes, power and toughness of a spell or permanent. -/
theorem face_down_profile (g : Game) (o : GO) (entry : Nat × (Int × Int) × Nat)
    (profile : g.down.find? (·.1 == o.p.id) = some entry) :
    let p := l1 g o.p
    p.name = 0 ∧ p.color = 0 ∧ p.tyP = some (0, true, []) ∧ p.subs = [] ∧
      p.cpt = some entry.2.1 := by
  have matchId := List.find?_some profile
  have down : g.down.any (·.1 == o.p.id) = true :=
    List.any_eq_true.mpr ⟨entry, List.mem_of_find?_eq_some profile, matchId⟩
  simp [l1, l1Hit, down, fdP, profile]

/-- 712.12: another player sees no printed face of a face-down spell
or permanent unless a reveal or look permission supplies it. -/
theorem face_down_hides_printed_face (g : Game) (viewer : Nat) (o : GO)
    (zone : o.zone = .stack ∨ o.zone = .battlefield)
    (down : downNow g o.p.id = true) (other : o.p.ctrl ≠ viewer)
    (reveal : (o.p.id, none) ∉ g.rvl) (look : (o.p.id, some viewer) ∉ g.rvl)
    (permission : (viewer, o.p.id) ∉ g.dlook) :
    faceName g viewer o = none := by
  rcases zone with zone | zone <;>
    simp [faceName, faceVisible, controlledFaceDownVisible, zone, down, other,
      reveal, look, permission, topVisible, forecastVisible]

/-- 712.4: inspect an actual double-faced card by its current identity.
Both printed faces are available only to a viewer allowed to see the card. -/
def lookDoubleFace (g : Game) (viewer card : Nat) : Option (SB.Perm × SB.Perm) := do
  let o ← objById g card
  if faceVisible g viewer o && !o.token && !o.copy && (o.lay == Lay.tdfc || o.lay == Lay.mdfc) then
    let front ← o.nrm
    let back ← o.alt.head?
    some (front, back)
  else none

theorem lookDoubleFace_allowed (g : Game) (viewer card : Nat) (o : GO) (front back : SB.Perm)
    (found : objById g card = some o) (visible : faceVisible g viewer o = true)
    (physicalCard : o.token = false ∧ o.copy = false) (layout : o.lay = Lay.tdfc ∨ o.lay = Lay.mdfc)
    (normal : o.nrm = some front) (alternate : o.alt.head? = some back) :
    lookDoubleFace g viewer card = some (front, back) := by
  rcases layout with layout | layout <;>
    simp [lookDoubleFace, found, visible, physicalCard.1, physicalCard.2, layout, normal, alternate]

theorem lookDoubleFace_hidden (g : Game) (viewer card : Nat) (o : GO)
    (found : objById g card = some o) (hidden : faceVisible g viewer o = false) :
    lookDoubleFace g viewer card = none := by
  simp [lookDoubleFace, found, hidden]

/-- 712.14: a face-down exiled card exposes neither its visible
name nor its printed faces without a separate look or reveal permission. -/
theorem exile_face_down_hidden (g : Game) (viewer : Nat) (o : GO)
    (found : objById g o.p.id = some o) (zone : o.zone = .exile)
    (down : downNow g o.p.id = true) (reveal : (o.p.id, none) ∉ g.rvl)
    (look : (o.p.id, some viewer) ∉ g.rvl) (permission : (viewer, o.p.id) ∉ g.dlook) :
    faceName g viewer o = none ∧ lookDoubleFace g viewer o.p.id = none := by
  have hidden : faceVisible g viewer o = false := by
    simp [faceVisible, controlledFaceDownVisible, zone, down, reveal, look, permission,
      topVisible, forecastVisible]
  exact ⟨by simp [faceName, hidden], lookDoubleFace_hidden g viewer o.p.id o found hidden⟩

#guard
  let front : SB.Perm :=
    { id := 1, ctrl := 0, name := 50, tough := 2, damage := 0, dt := false, legend := false }
  let back := { front with name := 51 }
  let card : GO := { zone := .exile, p := front, nrm := some front, alt := [back], lay := Lay.tdfc }
  let g : Game := { objs := [card], pls := [], fresh := 2, down := [(1, (2, 2), 0)], dlook := [(0, 1)] }
  ((lookDoubleFace g 0 1).map (fun (f, b) => (f.name, b.name))) == some (50, 51) &&
    (lookDoubleFace g 1 1).isNone && (lookDoubleFace g 0 2).isNone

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

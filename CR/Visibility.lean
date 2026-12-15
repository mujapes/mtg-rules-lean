import CR.GameActivate
import CR.GameTrig
import CR.GameMove
import CR.GameCards
import CR.GameSpell

/-! A card-face observation for a single viewer. The game still stores full state
and random inputs for the rules interpreter. Observations allow authorized looks
and reveals without exposing the positions of visible cards in a library. -/

namespace CR.Visibility
open CR CR.Gm

/-- Source identity, ability instance, and access mode. Mode zero reveals
the top card to all players. Mode one lets the controller look at it. -/
def topVisibilityTag : Nat := 122

def topVisibilityRow (source name ability : Nat) (everyone : Bool) : List Int :=
  [Int.ofNat source, Int.ofNat name, Int.ofNat ability, if everyone then 0 else 1]

def topAccess (g : Game) (viewer owner : Nat) : Bool :=
  (g.ext topVisibilityTag).any fun
    | [source, name, ability, mode] =>
      0 ≤ source && 0 ≤ name && 0 ≤ ability && (mode == 0 || (mode == 1 && viewer == owner)) &&
        (findBf g source.toNat).any (fun o =>
          let now := UNow.uNow g.tbase g o o.p.id
          let key := (name.toNat, ability.toNat)
          !(g.out.any (·.1 == o.p.id)) && now.ctrl == owner &&
            ((now.abP == some key.1 && !now.abX.contains key) || now.abG.contains key))
    | _ => false

def observedTop (g : Game) (viewer owner : Nat) : Option GO :=
  if topAccess g viewer owner then
    g.objs.find? (isZ .library owner)
  else none

def topFace (g : Game) (viewer owner : Nat) : Option Nat :=
  ((observedTop g viewer owner).filter fun o => !downNow g o.p.id).map (·.p.name)

def topVisible (g : Game) (viewer : Nat) (o : GO) : Bool :=
  o.zone == .library && !downNow g o.p.id &&
    ((observedTop g viewer o.owner).any (fun top => top.p.id == o.p.id))

def forecastVisible (g : Game) (o : GO) : Bool :=
  o.zone == .hand && (g.ext forecastRevealTag).any fun
    | [id, began] => id == (o.p.id : Int) && !((g.evs.drop began.toNat).any fun
        | .begin step _ => step != 1
        | _ => false)
    | _ => false

theorem newly_revealed_forecast (g : Game) (o : GO) (hand : o.zone = .hand) :
    forecastVisible (revealForecast g o.p.id) o = true := by
  simp [forecastVisible, revealForecast, hand]

/-- A player may look at the face-down spells and permanents they control.
The out record distinguishes phasing from the component storage zone. -/
def controlledFaceDownVisible (g : Game) (viewer : Nat) (o : GO) : Bool :=
  downNow g o.p.id && o.p.ctrl == viewer &&
    (o.zone == .stack || o.zone == .battlefield ||
      (o.zone == .phased && (g.out.any (·.1 == o.p.id))))

def faceVisible (g : Game) (viewer : Nat) (o : GO) : Bool :=
  g.rvl.contains (o.p.id, none) || g.rvl.contains (o.p.id, some viewer) ||
    g.dlook.contains (viewer, o.p.id) ||
    topVisible g viewer o || forecastVisible g o || controlledFaceDownVisible g viewer o ||
    (!downNow g o.p.id && (publicZ o.zone || (o.zone == .hand && o.owner == viewer)))

def faceName (g : Game) (viewer : Nat) (o : GO) : Option Nat :=
  if faceVisible g viewer o then some o.p.name else none

/-- A sorted multiset of visible names. Positions in the underlying object
list do not supply positions in this observation. -/
def zoneFaces (g : Game) (viewer owner : Nat) (zone : Zone) : List Nat :=
  ((g.objs.filter (isZ zone owner)).filterMap (faceName g viewer)).mergeSort (· ≤ ·)

/-- 404.1 and 404.2: graveyard inspection follows the pile order,
starting with the cards that acquired their zone timestamps most recently. -/
def graveyardCards (g : Game) (owner : Nat) : List GO :=
  (g.objs.filter (isZ .graveyard owner)).mergeSort fun a b => decide (b.p.ts ≤ a.p.ts)

def graveyardFaces (g : Game) (viewer owner : Nat) : List Nat :=
  (graveyardCards g owner).filterMap (faceName g viewer)

theorem graveyard_face_visible (g : Game) (viewer : Nat) (o : GO) (zone : o.zone = .graveyard)
    (up : downNow g o.p.id = false) : faceName g viewer o = some o.p.name := by
  simp [faceName, faceVisible, zone, up, publicZ]

theorem graveyard_top_newest (g : Game) (owner : Nat) (o : GO)
    (present : o ∈ g.objs) (zone : isZ .graveyard owner o = true)
    (latest : ∀ other ∈ g.objs, isZ .graveyard owner other = true → other ≠ o → other.p.ts < o.p.ts) :
    (graveyardCards g owner).head? = some o := by
  let pile := g.objs.filter (isZ .graveyard owner)
  let compare := fun (a b : GO) => decide (b.p.ts ≤ a.p.ts)
  have order : (graveyardCards g owner).Pairwise (fun a b => compare a b = true) :=
    List.pairwise_mergeSort (le := compare)
      (fun _ _ _ ab bc => by simp [compare] at ab bc ⊢; omega)
      (fun _ _ => by simp [compare]; omega) pile
  have perm : (graveyardCards g owner).Perm pile := List.mergeSort_perm _ _
  have includes : o ∈ graveyardCards g owner :=
    perm.mem_iff.mpr (List.mem_filter.mpr ⟨present, zone⟩)
  cases shape : graveyardCards g owner with
  | nil => simp [shape] at includes
  | cons first rest =>
    change some first = some o
    by_cases same : first = o
    · exact congrArg some same
    · have different : o ≠ first := fun equal => same equal.symm
      have later : o ∈ rest := by simpa [shape, different] using includes
      have firstIn : first ∈ pile := perm.mem_iff.mp (shape ▸ List.mem_cons_self)
      have member := List.mem_filter.mp firstIn
      have before := (List.pairwise_cons.mp (shape ▸ order)).1 o later
      simp [compare] at before
      exact False.elim (Nat.not_le_of_gt (latest first member.1 member.2 same) before)

def zoneCount (g : Game) (owner : Nat) (zone : Zone) : Nat :=
  (g.objs.filter (isZ zone owner)).length

theorem controller_sees_face_down (g : Game) (o : GO)
    (visible : controlledFaceDownVisible g o.p.ctrl o = true) :
    faceName g o.p.ctrl o = some o.p.name := by
  simp [faceName, faceVisible, visible]

theorem face_down_look_controlled (g : Game) (viewer : Nat) (o : GO)
    (visible : controlledFaceDownVisible g viewer o = true) : o.p.ctrl = viewer := by
  simp only [controlledFaceDownVisible, Bool.and_eq_true, beq_iff_eq] at visible
  exact visible.1.2

theorem library_card_requires_permission (g : Game) (viewer : Nat) (o : GO)
    (zone : o.zone = .library)
    (reveal : (o.p.id, none) ∉ g.rvl)
    (look : (o.p.id, some viewer) ∉ g.rvl)
    (permission : (viewer, o.p.id) ∉ g.dlook)
    (topHidden : topVisible g viewer o = false) :
    faceName g viewer o = none := by
  simp [faceName, faceVisible, forecastVisible, controlledFaceDownVisible, publicZ, zone, reveal, look, permission, topHidden]

theorem opponent_hand_card_requires_permission (g : Game) (viewer : Nat) (o : GO)
    (zone : o.zone = .hand) (opponent : o.owner ≠ viewer)
    (reveal : (o.p.id, none) ∉ g.rvl)
    (look : (o.p.id, some viewer) ∉ g.rvl)
    (permission : (viewer, o.p.id) ∉ g.dlook) (forecast : forecastVisible g o = false) :
    faceName g viewer o = none := by
  simp [faceName, faceVisible, topVisible, controlledFaceDownVisible, publicZ, zone, opponent, reveal, look, permission, forecast]

theorem owner_sees_hand_card (g : Game) (o : GO) (zone : o.zone = .hand)
    (up : downNow g o.p.id = false) : faceName g o.owner o = some o.p.name := by
  simp [faceName, faceVisible, zone, up, publicZ]

theorem private_look_visible (g : Game) (viewer : Nat) (o : GO)
    (look : (o.p.id, some viewer) ∈ g.rvl) : faceName g viewer o = some o.p.name := by
  simp [faceName, faceVisible, look]

/-- A reveal or look recorded for a previous object does not make the
new object visible after it moves into a library. Permission records must
refer to IDs already allocated by the game. -/
theorem moved_to_library_hides_new_object (g : Game) (viewer : Nat) (old : GO)
    (reveals : ∀ r ∈ g.rvl, r.1 < g.fresh)
    (looks : ∀ r ∈ g.dlook, r.2 < g.fresh)
    (ordinary : g.ext topVisibilityTag = []) :
    ∃ new ∈ (moveTo g old .library).objs, new.p.id = g.fresh ∧
      faceName (moveTo g old .library) viewer new = none := by
  let new : GO :=
    { old with
      zone := .library
      p := ({ old.p with id := g.fresh, ctrl := zctl old .library, ts := g.fresh }).reborn }
  refine ⟨new, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_⟩
  apply library_card_requires_permission _ _ _ rfl
  · intro stale
    exact Nat.lt_irrefl _ (reveals (g.fresh, none) stale)
  · intro stale
    exact Nat.lt_irrefl _ (reveals (g.fresh, some viewer) stale)
  · intro stale
    exact Nat.lt_irrefl _ (looks (viewer, g.fresh) stale)
  · simp [topVisible, observedTop, topAccess, moveTo, ordinary]

theorem name_change_hidden (g : Game) (viewer : Nat) (o : GO) (name : Nat)
    (hidden : faceVisible g viewer o = false) :
    faceName g viewer { o with p.name := name } = faceName g viewer o := by
  have same : faceVisible g viewer { o with p.name := name } = faceVisible g viewer o := rfl
  simp only [faceName, same, hidden, Bool.false_eq_true, ite_false]

theorem zoneFaces_no_positions (g : Game) (viewer owner : Nat) (zone : Zone) (objects : List GO)
    (permuted : objects.Perm g.objs) (ordinary : g.ext topVisibilityTag = []) :
    (zoneFaces { g with objs := objects } viewer owner zone).Perm (zoneFaces g viewer owner zone) := by
  have faces : faceName { g with objs := objects } viewer = faceName g viewer := by
    funext o
    have left : topAccess { g with objs := objects } viewer o.owner = false := by
      have rows : ({ g with objs := objects } : Game).ext topVisibilityTag = [] := ordinary
      unfold topAccess
      rw [rows]
      rfl
    have right : topAccess g viewer o.owner = false := by simp [topAccess, ordinary]
    have hiddenLeft : observedTop { g with objs := objects } viewer o.owner = none := by
      unfold observedTop
      rw [left]
      rfl
    have hiddenRight : observedTop g viewer o.owner = none := by
      unfold observedTop
      rw [right]
      rfl
    simp only [faceName, faceVisible, topVisible, controlledFaceDownVisible, hiddenLeft, hiddenRight, Option.any_none, Bool.and_false]
    rfl
  unfold zoneFaces
  rw [faces]
  exact (List.mergeSort_perm _ _).trans
    (((permuted.filter (isZ zone owner)).filterMap (faceName g viewer)).trans (List.mergeSort_perm _ _).symm)

theorem zoneFaces_same_under_reorder (g : Game) (viewer owner : Nat) (zone : Zone)
    (objects : List GO) (permuted : objects.Perm g.objs) (ordinary : g.ext topVisibilityTag = []) :
    zoneFaces { g with objs := objects } viewer owner zone = zoneFaces g viewer owner zone := by
  have sorted (state : Game) : (zoneFaces state viewer owner zone).Pairwise (· ≤ ·) := by
    unfold zoneFaces
    apply List.Pairwise.imp (fun ordered => of_decide_eq_true ordered)
    apply List.pairwise_mergeSort
    · intro i j k ij jk
      simp only [decide_eq_true_eq] at *
      omega
    · intro i j
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
  exact List.Perm.eq_of_pairwise (fun i j _ _ ij ji => Nat.le_antisymm ij ji)
    (sorted _) (sorted _) (zoneFaces_no_positions g viewer owner zone objects permuted ordinary)

theorem topFace_visible (g : Game) (viewer owner : Nat) (o : GO)
    (access : topAccess g viewer owner = true) (top : g.objs.find? (isZ .library owner) = some o)
    (up : downNow g o.p.id = false) : topFace g viewer owner = some o.p.name := by
  simp [topFace, observedTop, access, top, Option.filter, up]

end CR.Visibility

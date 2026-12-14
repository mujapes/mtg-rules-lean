import CR.GameTrig
import CR.GameCards
import CR.GameSpell

/-! A card-face observation for a single viewer. The game still stores full state
and random inputs for the rules interpreter. Observations allow authorized looks
and reveals without exposing the positions of visible cards in a library. -/

namespace CR.Visibility
open CR CR.Gm

def faceVisible (g : Game) (viewer : Nat) (o : GO) : Bool :=
  g.rvl.contains (o.p.id, none) || g.rvl.contains (o.p.id, some viewer) ||
    g.dlook.contains (viewer, o.p.id) ||
    (!downNow g o.p.id && (publicZ o.zone || (o.zone == .hand && o.owner == viewer)))

def faceName (g : Game) (viewer : Nat) (o : GO) : Option Nat :=
  if faceVisible g viewer o then some o.p.name else none

/-- A sorted multiset of visible names. Positions in the underlying object
list do not supply positions in this observation. -/
def zoneFaces (g : Game) (viewer owner : Nat) (zone : Zone) : List Nat :=
  ((g.objs.filter (isZ zone owner)).filterMap (faceName g viewer)).mergeSort (· ≤ ·)

def zoneCount (g : Game) (owner : Nat) (zone : Zone) : Nat :=
  (g.objs.filter (isZ zone owner)).length

theorem library_card_requires_permission (g : Game) (viewer : Nat) (o : GO)
    (zone : o.zone = .library)
    (reveal : (o.p.id, none) ∉ g.rvl)
    (look : (o.p.id, some viewer) ∉ g.rvl)
    (permission : (viewer, o.p.id) ∉ g.dlook) :
    faceName g viewer o = none := by
  simp [faceName, faceVisible, publicZ, zone, reveal, look, permission]

theorem opponent_hand_card_requires_permission (g : Game) (viewer : Nat) (o : GO)
    (zone : o.zone = .hand) (opponent : o.owner ≠ viewer)
    (reveal : (o.p.id, none) ∉ g.rvl)
    (look : (o.p.id, some viewer) ∉ g.rvl)
    (permission : (viewer, o.p.id) ∉ g.dlook) :
    faceName g viewer o = none := by
  simp [faceName, faceVisible, publicZ, zone, opponent, reveal, look, permission]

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
    (looks : ∀ r ∈ g.dlook, r.2 < g.fresh) :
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

theorem name_change_hidden (g : Game) (viewer : Nat) (o : GO) (name : Nat)
    (hidden : faceVisible g viewer o = false) :
    faceName g viewer { o with p.name := name } = faceName g viewer o := by
  have same : faceVisible g viewer { o with p.name := name } = faceVisible g viewer o := rfl
  simp only [faceName, same, hidden, Bool.false_eq_true, ite_false]

theorem zoneFaces_no_positions (g : Game) (viewer owner : Nat) (zone : Zone) (objects : List GO)
    (permuted : objects.Perm g.objs) :
    (zoneFaces { g with objs := objects } viewer owner zone).Perm (zoneFaces g viewer owner zone) := by
  have faces : faceName { g with objs := objects } viewer = faceName g viewer := rfl
  unfold zoneFaces
  rw [faces]
  exact (List.mergeSort_perm _ _).trans
    (((permuted.filter (isZ zone owner)).filterMap (faceName g viewer)).trans (List.mergeSort_perm _ _).symm)

theorem zoneFaces_same_under_reorder (g : Game) (viewer owner : Nat) (zone : Zone)
    (objects : List GO) (permuted : objects.Perm g.objs) :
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
    (sorted _) (sorted _) (zoneFaces_no_positions g viewer owner zone objects permuted)

end CR.Visibility

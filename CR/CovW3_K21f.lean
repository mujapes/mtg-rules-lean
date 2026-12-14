import CR.CovW3_K21
import CR.CovW1_K25
/-!
# W3 K21: hideaway (702.75a) on the machine's keyword table

"Hideaway N": when this permanent enters, look at the top N cards of your library (their ids are
read as the effect resolves, CovW1_K25.freeze), exile one of them face down (Game.dpile: a face-down
exiled card; key 175 for hideaway) with the look permission for the permanent's controller
(Game.dlook), and put the rest on the bottom of your library in a random order (EffI.bottom: the
game's random order Game.rnd).
-/
namespace CR.CovW3_K21f
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW3_K21 CR.CovW1_K25

def fHideaway : Nat := 219

def hideawayT : KT := { flag := fHideaway, pat := fun _ o _ e => etbP o e }

/-- the card exiled: the controller's choice among the looked-at cards (else the first) -/
def hidePick (g : Game) (pl key : Nat) (ids : List Nat) : Nat :=
  if ids.contains (g.picks (pl, key)) then g.picks (pl, key) else ids.headD 0

/-- face down in exile with the controller's look permission -/
def hideB (pl x : Nat) (g : Game) : Game := { g with dpile := (x, g.cleanups, 175) :: g.dpile, dlook := (pl, x) :: g.dlook }

def hideRest (pl c : Nat) (ids : List Nat) : EffI := .bottom pl (fun o => ids.contains o.p.id && o.p.id != c)

def hideawayE (k : Nat × Nat) : EffI :=
  freeze (ktC k) (ktP k) [] fun ids =>
    .look (fun g => hidePick g (ktC k) k.2 ids) fun c =>
      .seq (.bind (.move c .exile) (fun x => .book (hideB (ktC k) x) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))
           (hideRest (ktC k) c ids)

/-- THEOREM (702.75a): hideaway triggers exactly when its permanent enters -/
theorem hideaway_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    hideawayT.pat v o p e = some x ↔ ∃ old fr, e = .zone old o.p.id fr .battlefield ∧ x = o.p.id := etbP_iff o e x

/-- THEOREM (702.75a): after looking at the cards ids, the chosen one is exiled (a new object whose id
is the game's object counter, 400.7) face down, the controller may look at it, and the rest of the
looked-at cards are put on the bottom of the library in the random order -/
theorem hideaway_eff (k : Nat × Nat) (g : Game) :
    ∃ ids : List Nat, (hideawayE k).run g =
      (hideRest (ktC k) (hidePick g (ktC k) k.2 ids) ids).run
        (hideB (ktC k) g.fresh ((EffI.move (hidePick g (ktC k) k.2 ids) .exile).run g)) := by
  obtain ⟨ids, h⟩ := freeze_run (ktC k) (fun ids =>
    .look (fun g => hidePick g (ktC k) k.2 ids) fun c =>
      .seq (.bind (.move c .exile) (fun x => .book (hideB (ktC k) x) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))
           (hideRest (ktC k) c ids)) g (ktP k) []
  exact ⟨ids, h⟩

/-- THEOREM (702.75a): the hidden card is face down in exile and its looker is the controller -/
theorem hide_face_down (pl x : Nat) (g : Game) :
    (hideB pl x g).dpile.any (·.1 == x) = true ∧ (pl, x) ∈ (hideB pl x g).dlook := by
  simp [hideB]

/-- THEOREM (702.75a, 401.4): the rest go to the bottom in the game's random order: pl's library
afterwards = the cards not moved, then the moved ones sorted by the random key -/
theorem hide_rest_bottom (pl c : Nat) (ids : List Nat) (g : Game) (hidden : NoPublicLibrary g) :
    ((hideRest pl c ids).run g).objs = botObjs g pl (fun o => ids.contains o.p.id && o.p.id != c) := by
  exact congrArg Game.objs (bottom_private g pl _ hidden)

end CR.CovW3_K21f

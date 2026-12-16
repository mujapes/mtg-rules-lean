import CR.GameValidAllP6
import CR.GraveCastLoop
/-!
# 702.127 aftermath (split cards, 709)
* the aftermath half can be cast ONLY from a graveyard
* cast from a graveyard: whenever it would leave the stack (resolve, countered, fizzle) it's exiled
-/
namespace CR.Aft

inductive Z where | hand | gy | exile | stack | lib
deriving DecidableEq

def castOK (aftermathHalf : Bool) (from_ : Z) : Bool := !aftermathHalf || from_ == .gy

def leaveStack (castFrom : Z) (dest : Z) : Z := if castFrom == .gy then .exile else dest

theorem not_from_hand : castOK true .hand = false := rfl
theorem from_gy : castOK true .gy = true := rfl
theorem other_half_free (z : Z) : castOK false z = true := rfl
/-- any destination (graveyard on resolve/counter, library, hand) becomes exile -/
theorem always_exiled (d : Z) : leaveStack .gy d = .exile := rfl
theorem hand_cast_normal (d : Z) : leaveStack .hand d = d := rfl
end CR.Aft

namespace CR.Aftermath
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- Configure the half's printed permission and zone restriction. -/
def withAftermath (R : Rules) (half : Nat → Bool) : Rules :=
  { R with aftermath := fun n => half n || R.aftermath n
           gyc := fun n => if half n then some (none, true) else R.gyc n }

/-- A configured aftermath half rejects a cast from any nongraveyard zone. -/
theorem half_graveyard_only (R : Rules) (g : Game) (pl card : Nat) (o : GO)
    (found : objById g card = some o) (ability : R.aftermath o.p.name = true)
    (elsewhere : o.zone ≠ .graveyard) : castCostProhibited R g pl card = true := by
  simp [castCostProhibited, aftermathCastBlocked, found, ability, elsewhere]

/-- Aftermath marks its spell for exile even with a separate cast permission. -/
theorem aftermath_cast_exiles (R : Rules) (g : Game) (pl card : Nat) (o : GO) (alt : Option Nat)
    (ability : R.aftermath o.p.name = true) (graveyard : o.zone = .graveyard) (destination : Zone) :
    exZ (gyMark (graveCastReceipt R g pl card o alt) g) g.fresh destination = .exile := by
  simp [graveCastReceipt, ability, graveyard, exZ, gyMark]

/-- With its exile instruction recorded, an aftermath spell leaves
the stack for the exile zone unless another replacement changes that move. -/
theorem aftermath_leaves_for_exile (s : WG) (spell : Nat) (destination : Zone) (o : GO)
    (marked : (s.g.ext 11).any (· == [Int.ofNat spell]) = true)
    (found : s.g.objs.find? (fun x => x.p.id == spell && x.zone == .stack) = some o)
    (unchanged : ∀ r ∈ ReplGame.rows s.g, r.applies (.move spell .stack .exile {}) = false) :
    Event.zone spell s.g.fresh .stack .exile ∈ (leaveStack s spell destination).g.evs ∧
      ∃ card ∈ (leaveStack s spell destination).g.objs, card.zone = .exile ∧ card.p.id = s.g.fresh :=
  CR.GraveCastLoop.exiled_instead s spell destination o marked found unchanged

#guard
  let front : SB.Perm :=
    { id := 1, name := 30, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.sorcery }
  let first := { front with name := 31 }
  let second := { front with name := 32 }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let base : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun n => if n == 32 then ⟨{}, 2, 0, {}⟩ else ⟨{}, 1, 0, {}⟩,
      sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true }
  let rules := withAftermath base (· == 32)
  let step := gstep rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false
  let start (zone : Zone) (half : Nat) (free : Bool := false) : FC :=
    let board : Game :=
      { objs := [{ zone := zone, p := front, nrm := some front, alt := [first, second], lay := Lay.split }]
        pls := [player, player], fresh := 2, faceCh := fun _ => half
        fcast := if free then [(0, 1, none)] else [] }
    { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := board }, active := 0, holder := 0, passes := 0 }, pools := [{ c := 2 }, {}] } } }
  let propose := FIn.castC 1 0 0 []
  let cast := step (start .graveyard 2) propose
  let hand := step (start .hand 1) propose
  let resolved := (step (step cast (.m .pass)) (.m .pass)).cc.c.ps.s.g
  let refused (s : FC) := s.cc.c.ps.s.g.fresh == 2 && s.cc.c.ps.s.stack.isEmpty
  (objById cast.cc.c.ps.s.g 2).any (fun o => o.zone == .stack && o.p.name == 32) &&
    (cast.cc.c.pools.head?).any (·.c == 0) &&
    (objById resolved 3).any (fun o => o.zone == .exile && o.p.name == 30) &&
    (objById hand.cc.c.ps.s.g 2).any (fun o => o.zone == .stack && o.p.name == 31) &&
    refused (step (start .hand 2) propose) &&
    refused (step (start .exile 2 true) propose) &&
    refused (step (start .graveyard 1) propose)

end CR.Aftermath

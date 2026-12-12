import CR.FcastRun
import CR.Dredge
/-!
# 702.52 dredge in the loop: a 614.11 draw replacement through RCtx.drawR

The player's dredge choice `ch g ap` = `some (card, N)` (or none). The replacement exists only
while it is legal (702.52a: card is in ap's graveyard; 702.52b: ap has at least N library cards);
otherwise drawR gives none and the loop's ordinary draw (drawG) happens. The replacing effect
is built from the core effect language only: N single mills (EffI.first top library card to the
graveyard, 701.17a) then the card from the graveyard to hand (EffI.move), so every whole-game
theorem about EffI (validity, seats, no new free casts) covers it with no new core case.
-/
namespace CR.DredgeRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.SeatOK CR.FcastRun

/-- the library cards ap would mill (in library, not on the stack) -/
def libQ (ap : Nat) (o : GO) : Bool := o.zone != .stack && isLib ap o

def libCount (g : Game) (ap : Nat) : Nat := (g.objs.filter (libQ ap)).length

def inGy (g : Game) (ap c : Nat) : Bool :=
  g.objs.any fun o => o.p.id == c && o.zone == .graveyard && holderOf o == ap

/-- mill N one card at a time, then return the dredge card -/
def dredgeE (ap c : Nat) : Nat → EffI
  | 0 => .move c .hand
  | k + 1 => .seq (.first (libQ ap) .graveyard) (dredgeE ap c k)

/-- 702.52a/b as a draw replacement -/
def dredgeR (ch : Game → Nat → Option (Nat × Nat)) (g : Game) (ap : Nat) : Option EffI :=
  match ch g ap with
  | some (c, k) => if inGy g ap c && k ≤ libCount g ap then some (dredgeE ap c k) else none
  | none => none

/-- the dredge context: any base context with its drawR replaced -/
def withDredge (X : RCtx) (ch : Game → Nat → Option (Nat × Nat)) : RCtx := { X with drawR := dredgeR ch }

/-- 702.52b: short of N library cards there is no replacement: the draw is the ordinary one -/
theorem short_draws (ch : Game → Nat → Option (Nat × Nat)) (g : Game) (ap c k : Nat)
    (hc : ch g ap = some (c, k)) (h : libCount g ap < k) : dredgeR ch g ap = none := by
  simp [dredgeR, hc]; intro _; omega

/-- 702.52a: a card not in ap's graveyard never dredges -/
theorem not_in_gy (ch : Game → Nat → Option (Nat × Nat)) (g : Game) (ap c k : Nat)
    (hc : ch g ap = some (c, k)) (h : inGy g ap c = false) : dredgeR ch g ap = none := by
  simp [dredgeR, hc, h]

/-- the legal dredge replaces the draw by exactly N mills and the return -/
theorem legal_dredges (ch : Game → Nat → Option (Nat × Nat)) (g : Game) (ap c k : Nat)
    (hc : ch g ap = some (c, k)) (hg : inGy g ap c = true) (hk : k ≤ libCount g ap) :
    dredgeR ch g ap = some (dredgeE ap c k) := by
  simp [dredgeR, hc, hg, hk]

theorem dredgeE_seat (n ap c : Nat) : ∀ k, (dredgeE ap c k).seatOK n
  | 0 => trivial
  | k + 1 => ⟨trivial, dredgeE_seat n ap c k⟩

theorem dredgeE_NG (P : Pm → Prop) (ap c : Nat) : ∀ k, NG P (dredgeE ap c k)
  | 0 => trivial
  | k + 1 => ⟨trivial, dredgeE_NG P ap c k⟩

/-- whole-game side conditions: dredge keeps every player a seat (RCtxOK) and creates no free
cast permission (DrawNG), so the loop theorems that take them apply to games with dredge -/
theorem dredge_rctx_ok (n : Nat) (X : RCtx) (ch) (hS : ∀ g s e, X.skThen g s = some e → e.seatOK n) : RCtxOK n (withDredge X ch) := by
  refine ⟨?_, hS⟩
  intro g ap e he
  simp only [withDredge, dredgeR] at he
  split at he
  · split at he
    · cases he; exact dredgeE_seat n ap _ _
    · cases he
  · cases he

theorem dredge_drawNG (P : Pm → Prop) (X : RCtx) (ch) (hS : ∀ g s e, X.skThen g s = some e → NG P e) : DrawNG P (withDredge X ch) := by
  refine ⟨?_, hS⟩
  intro g ap e he
  simp only [withDredge, dredgeR] at he
  split at he
  · split at he
    · cases he; exact dredgeE_NG P ap _ _
    · cases he
  · cases he

end CR.DredgeRun

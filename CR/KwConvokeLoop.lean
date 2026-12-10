import CR.GameValidAll
import CR.ExtStore
/-!
# 702.51 convoke on the loop's castC (R32, item 3) — a LEAF on the generic cast cost part

The caster's convoke choice is an input of the game (like Game.picks): Game.ext tag 5 rows
[spell id it is for (the id the spell gets: g.fresh when it is cast), caster, creature ids...]. With
`Rules.xcast = convokeX cv` and `Rules.cred = cvRed cv` (cv nm = card data: the card has convoke):
* the generic part of the cost is reduced by one for each chosen creature that can pay (cvRed;
  OWN CALL HOLES R32-4: each convoking creature pays {1} of the generic part — colored mana paid by a
  creature of that colour, 702.51a, is not separated: the loop's reduction is generic only)
  R82: superseded at rule-model level by CR/KwConvokeColor (colour payment); loop wiring is GAPS 361
* those creatures are tapped as the cast goes through (convokeX, through fdIn: only if the cast goes
  through), nothing else changes (Kept: every invariant holds by the once-for-all proof)
* 702.51a: only untapped creatures the caster controls can convoke (canConvoke)
* 702.51c: "convoked": the creatures tapped this way (convoked)
* 702.51d: multiple instances are redundant (cv is a Bool: one instance or many, the same rule)
-/
namespace CR.KwConvokeLoop
open CR CR.Gm CR.GameValid CR.GameValidAll CR.Ext

def cvTag : Nat := 5

/-- the creatures chosen to convoke the spell about to get id g.fresh -/
def chosen (g : Game) : List Nat :=
  (((get g cvTag).find? fun r => r.head? == some (g.fresh : Int)).map fun r => (r.drop 2).map Int.toNat).getD []

/-- 702.51a: an untapped creature the caster controls on the battlefield -/
def canConvoke (pl : Nat) (o : GO) : Bool := onBf o && o.p.isCreature && !o.p.tapped && o.p.ctrl == pl

def cvF (g : Game) (pl : Nat) (o : GO) : GO :=
  if (chosen g).contains o.p.id && canConvoke pl o then { o with p := { o.p with tapped := true } } else o

/-- the caster recorded in the choice row (second entry), defaulting to 0 -/
def caster (g : Game) : Nat :=
  (((get g cvTag).find? fun r => r.head? == some (g.fresh : Int)).bind fun r => (r.drop 1).head?).map Int.toNat |>.getD 0

/-- the convoke cast cost part: for a card with convoke, tap the chosen creatures that can pay -/
def convokeX (cv : Nat → Bool) : XCast where
  h := fun g nm o => if cv nm then cvF g (caster g) o else o
  hh := by
    intro g nm o; simp only []
    split
    · unfold cvF; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- the matching reduction (601.2f): one generic mana per chosen creature that can pay -/
def cvRed (cv : Nat → Bool) (g : Game) (pl nm : Nat) : Nat :=
  if cv nm then ((chosen g).filter fun i => g.objs.any fun o => o.p.id == i && canConvoke pl o).length else 0

/-- THEOREM (702.51a/c): a chosen creature that can pay is tapped by the cast cost part ("convoked") -/
theorem convoked (cv : Nat → Bool) (g : Game) (nm : Nat) (o : GO) (hc : cv nm = true) (hi : o.p.id ∈ chosen g)
    (hk : canConvoke (caster g) o = true) : ((convokeX cv).h g nm o).p.tapped = true := by
  simp only [convokeX, hc, ite_true, cvF]
  rw [if_pos (by simp [hi, hk])]

/-- THEOREM (702.51a): a tapped creature, or one another player controls, is not tapped again / taken -/
theorem not_convoked (cv : Nat → Bool) (g : Game) (nm : Nat) (o : GO) (hk : canConvoke (caster g) o = false) :
    (convokeX cv).h g nm o = o := by
  simp only [convokeX]; split
  · unfold cvF; rw [if_neg (by simp [hk])]
  · rfl

/-- THEOREM: a card without convoke: no reduction, no creature tapped -/
theorem no_convoke (cv : Nat → Bool) (g : Game) (pl nm : Nat) (o : GO) (hc : cv nm = false) :
    cvRed cv g pl nm = 0 ∧ (convokeX cv).h g nm o = o := by
  simp [cvRed, convokeX, hc]

/-- THEOREM (601.2f with 702.51): the reduction never exceeds the number of creatures chosen -/
theorem cvRed_le (cv : Nat → Bool) (g : Game) (pl nm : Nat) : cvRed cv g pl nm ≤ (chosen g).length := by
  unfold cvRed; split
  · exact List.length_filter_le _ _
  · exact Nat.zero_le _

/-- THEOREM (702.51b): convoke changes nothing about the object's identity, zone, token flag, owner, controller -/
theorem convoke_kept (cv : Nat → Bool) (g : Game) (nm : Nat) : Kept ((convokeX cv).h g nm) := (convokeX cv).hh g nm

end CR.KwConvokeLoop

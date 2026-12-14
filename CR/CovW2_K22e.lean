import CR.KwConvokeLoop
import CR.CostReduce
/-!
# W2 K22: offering's reduction (118.7 by a mana cost) and improvise (a generic cast cost part)

* offering: the cast input applies the coloured 601.2f reduction `redCC (credCF ...)` (R83) by 118.7
  (Cost.redBy); with offering the reduction is the sacrificed permanent's mana cost (card data
  Rules.credC reading the sacrifice choice).
* improvise: like convoke (KwConvokeLoop) on the generic cast cost part (Rules.xcast, applied by the loop
  only when the cast goes through) and Rules.cred: the caster's choice of artifacts is an input (ext 56
  rows [spell id, caster, artifact ids...]); each chosen untapped artifact the caster controls is tapped
  and pays one generic mana.
-/
namespace CR.CovW2_K22e
open CR CR.Gm CR.GameValid CR.GameValidAll CR.Ext

/-- THEOREM (702.48c, 118.7): offering's reduction by the sacrificed permanent's mana cost r: each coloured
(and colourless) symbol of r reduces the same symbol of the total cost; any excess of a type and r's
generic mana reduce the generic part -/
theorem offering_reduction (r : Cost) (nm : Nat) (cost : Nat → Cost) :
    redCC r nm cost nm = (cost nm).redBy r ∧
    (redCC r nm cost nm).colored = CostReduce.sub6 (cost nm).colored (r.colored.add r.phy) ∧
    (redCC r nm cost nm).generic = (cost nm).generic - (r.generic + r.snowS + CostReduce.over6 (cost nm).colored (r.colored.add r.phy)) := by
  have e : redCC r nm cost nm = (cost nm).redBy r := by simp [redCC]
  rw [e]; exact ⟨rfl, CostReduce.excess_to_generic _ _⟩

def impTag : Nat := 56

/-- the artifacts chosen to improvise the spell about to get id g.fresh -/
def impChosen (g : Game) : List Nat :=
  (((get g impTag).find? fun r => r.head? == some (g.fresh : Int)).map fun r => (r.drop 2).map Int.toNat).getD []

def impCaster (g : Game) : Nat :=
  (((get g impTag).find? fun r => r.head? == some (g.fresh : Int)).bind fun r => (r.drop 1).head?).map Int.toNat |>.getD 0

/-- 702.126a: an untapped artifact the caster controls on the battlefield -/
def canImp (pl : Nat) (o : GO) : Bool := onBf o && o.p.hasType SB.CT.artifact && !o.p.tapped && o.p.ctrl == pl

def impF (g : Game) (pl : Nat) (o : GO) : GO :=
  if (impChosen g).contains o.p.id && canImp pl o then { o with p := { o.p with tapped := true } } else o

/-- the improvise cast cost part: for a card with improvise, tap the chosen artifacts that can pay -/
def improviseX (iv : Nat → Bool) : XCast where
  h := fun g nm o => if iv nm then impF g (impCaster g) o else o
  hh := by
    intro g nm o; simp only []
    split
    · unfold impF; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- the matching reduction: one generic mana per chosen artifact that can pay -/
def impRed (iv : Nat → Bool) (g : Game) (pl nm : Nat) : Nat :=
  if iv nm then ((impChosen g).filter fun i => g.objs.any fun o => o.p.id == i && canImp pl o).length else 0

/-- THEOREM (702.126a): improvise: for each generic mana of the total cost the caster may tap an untapped
artifact they control rather than pay it: each chosen artifact that can pay is tapped by the cast's cost
part, any other object is untouched, and the generic reduction is at most one per chosen artifact -/
theorem improvise (iv : Nat → Bool) (g : Game) (nm pl : Nat) (o : GO) (hc : iv nm = true) :
    ((impChosen g).contains o.p.id = true → canImp (impCaster g) o = true → ((improviseX iv).h g nm o).p.tapped = true) ∧
    (canImp (impCaster g) o = false → (improviseX iv).h g nm o = o) ∧
    impRed iv g pl nm ≤ (impChosen g).length := by
  refine ⟨fun hi hk => ?_, fun hk => ?_, ?_⟩
  · simp only [improviseX, hc, ite_true, impF]; rw [if_pos (by rw [hi, hk]; rfl)]
  · simp only [improviseX, hc, ite_true, impF]; rw [if_neg (by simp [hk])]
  · simp only [impRed, hc, ite_true]; exact List.length_filter_le _ _

end CR.CovW2_K22e

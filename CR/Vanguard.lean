import CR.Pregame
/-!
# 211 Hand modifier, 212 Life modifier (vanguard), with 103.4/103.5/402.2, on the real Game (R19)

A vanguard card's owner pl has a hand modifier `hm pl` and a life modifier `lm pl` (integers;
0 for a player without a vanguard card).

* 103.5a + 211.1 + 902.5  starting hand size = 7 + hand modifier: the opening draw is `drawN` of that many
          (drawN 7 = Pregame.draw7; drawN keeps the pregame invariant DQ for any count)
* 402.2 + 211.1 + 902.5b  maximum hand size = 7 + hand modifier: the Rules entry `vgMax`; with modifier
          0 it is the default 7 (vgMax_zero); overMax reads it (over_iff)
* 103.4 + 212.1 + 902.4  starting life = 20 + life modifier (`vgLife`): every player's life is set
          (vgLife_life), other player fields untouched
A modifier that would make the size negative gives 0 (Int.toNat): OWN CALL (HOLES-FILLED R19-1).
-/
namespace CR.Vanguard
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Pregame

/-- draw k cards one by one (103.5 with a starting hand size of k) -/
def drawN (pl k : Nat) (g : Game) : Game := (List.range k).foldl (fun g _ => drawG pl g) g

theorem drawN_seven (pl : Nat) (g : Game) : drawN pl 7 g = draw7 pl g := rfl

theorem drawN_DQ (pl k : Nat) (s : WG) (h : DQ s) : DQ { s with g := drawN pl k s.g } := by
  unfold drawN
  generalize List.range k = l
  induction l generalizing s with
  | nil => exact h
  | cons _ t ih =>
    simp only [List.foldl_cons]
    exact ih { s with g := drawG pl s.g } (drawG_DQ pl s h)

/-- 211.1/103.5: starting hand size of pl -/
def startHand (hm : Nat → Int) (pl : Nat) : Nat := (7 + hm pl).toNat

theorem startHand_zero (pl : Nat) : startHand (fun _ => 0) pl = 7 := rfl

/-- the vanguard opening draw -/
def vgDraw (hm : Nat → Int) (pl : Nat) (g : Game) : Game := drawN pl (startHand hm pl) g

theorem vgDraw_standard (pl : Nat) (g : Game) : vgDraw (fun _ => 0) pl g = draw7 pl g := rfl

/-- 211.1/402.2: maximum hand size with a hand modifier -/
def vgMax (hm : Nat → Int) : Game → Nat → Option Nat := fun _ pl => some (startHand hm pl)

theorem vgMax_zero : vgMax (fun _ => 0) = fun _ _ => some 7 := rfl

theorem over_iff (R : Rules) (hm : Nat → Int) (g : Game) (pl : Nat) (h : R.maxHand = vgMax hm) :
    overMax R g pl = decide ((7 + hm pl).toNat < handSize g pl) := by
  simp [overMax, h, vgMax, startHand]

/-- a plus modifier raises the maximum, a minus one lowers it -/
theorem startHand_mono (hm hm' : Nat → Int) (pl : Nat) (h : hm pl ≤ hm' pl) :
    startHand hm pl ≤ startHand hm' pl := by
  unfold startHand; omega

/-- 212.1/103.4: starting life totals -/
def vgLife (lm : Nat → Int) (g : Game) : Game :=
  { g with pls := g.pls.mapIdx fun i p => { p with life := 20 + lm i } }

theorem vgLife_life (lm : Nat → Int) (g : Game) (i : Nat) (p : SB.Pl) (h : g.pls[i]? = some p) :
    (vgLife lm g).pls[i]? = some { p with life := 20 + lm i } := by
  simp [vgLife, List.getElem?_mapIdx, h]

theorem vgLife_standard (g : Game) (i : Nat) (p : SB.Pl) (h : g.pls[i]? = some p) :
    (vgLife (fun _ => 0) g).pls[i]? = some { p with life := 20 } := by
  simpa using vgLife_life (fun _ => 0) g i p h

theorem vgLife_length (lm : Nat → Int) (g : Game) : (vgLife lm g).pls.length = g.pls.length := by
  simp [vgLife]

theorem vgLife_objs (lm : Nat → Int) (g : Game) : (vgLife lm g).objs = g.objs := rfl

end CR.Vanguard

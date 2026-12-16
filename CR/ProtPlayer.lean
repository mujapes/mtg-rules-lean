import CR.KwColour
/-!
# GAPS 137 leftovers: multicoloured / monocoloured qualities (105.4), player protection vs
targeting (702.16b) and vs Auras enchanting players (702.16c/e + 704.5m)

* `Qual.hits` case 7: q = 7 multicoloured (two or more colours now, layer 5), q = 15
  monocoloured (exactly one), read by every protection/landwalk check
* `legalT6`: the loop's target rule with protection on top for BOTH kinds of target: an object
  with protection (live kwP6) or a player with protection (Pl.prot) from the source can't be
  targeted by it
* 704.5m: an Aura enchanting a player who has protection from it goes to the graveyard
  (SB.G.shieldPl, filled by bfView from Pl.prot)
-/
namespace CR.ProtPlayer
open CR CR.Gm CR.GameValid CR.GameValidStack CR.KwLoop CR.KwColour

/-! ## 105.4 -/

theorem hits_multi (g : Game) (s : SB.Perm) : Qual.hits g 7 s = decide (2 ≤ nCol (colNow g s)) := by
  simp [Qual.hits]

theorem hits_mono (g : Game) (s : SB.Perm) : Qual.hits g 15 s = (nCol (colNow g s) == 1) := by
  simp [Qual.hits]

/-- 105.4: a colourless object is neither multicoloured nor monocoloured -/
theorem colourless_neither (c : Nat) (h : c = 0) : nCol c = 0 := by
  subst h; decide

/-- THEOREM (702.16a + 105.4): protection from multicoloured shields from a source exactly when
the source has two or more colours now (after every layer-5 effect) -/
theorem prot_multi (g : Game) (o : GO) (s : SB.Perm)
    (hv : (SB.Flag.protection, 7) ∈ kwP6 g o) (hs : 2 ≤ nCol (colNow g s)) : protFrom g o s = true :=
  (protFrom_iff g o s).2 ⟨_, hv, rfl, by rw [hits_multi]; simpa using hs⟩

theorem prot_mono (g : Game) (o : GO) (s : SB.Perm)
    (hv : (SB.Flag.protection, 15) ∈ kwP6 g o) (hs : nCol (colNow g s) = 1) : protFrom g o s = true :=
  (protFrom_iff g o s).2 ⟨_, hv, rfl, by rw [hits_mono]; simpa using hs⟩

/-! ## 702.16b: targets, objects and players -/

/-- protection-only target wrapper (kept for its theorems); the loop itself now always applies
the full general rule GameValidStack.legalG / tgtGen (CR/TargetRule.lean) -/
def legalT6 (legalT : Game → Nat → Tgt → Bool) (g : Game) (src : Nat) : Tgt → Bool
  | .obj t => legalT g src (.obj t) && !protDmg g src t
  | .pl p => legalT g src (.pl p) && !protDmgPl g src p

/-- THEOREM (702.16b): a player with protection from a source can't be targeted by it -/
theorem prot_pl_no_target (legalT) (g : Game) (src pl : Nat) (s : GO) (hs : objById g src = some s)
    (hp : protPl g pl s.p = true) : legalT6 legalT g src (.pl pl) = false := by
  simp [legalT6, protDmgPl, hs, hp]

/-- THEOREM (702.16b): the same for objects (agrees with legalTP6) -/
theorem prot_obj_no_target (legalT) (g : Game) (src t : Nat) (h : protDmg g src t = true) :
    legalT6 legalT g src (.obj t) = false := by simp [legalT6, h]

/-- without protection nothing changes: legalT6 is the base rule -/
theorem legalT6_pl_base (legalT) (g : Game) (src pl : Nat) (h : protDmgPl g src pl = false) :
    legalT6 legalT g src (.pl pl) = legalT g src (.pl pl) := by simp [legalT6, h]

/-! ## 704.5m with a player host -/

/-- THEOREM (704.5m + 702.16c/e): an Aura enchanting a player who has protection from it is put
into its owner's graveyard by the next SBA check -/
theorem prot_pl_aura_dies (g : Game) (o : SB.Perm) (q : Nat) (ha : o.aura = true) (hat : o.attached = none)
    (hq : o.attachedPl = some q) (hs : shieldPlAtt g q o.id = true) : SB.dies (bfView g) o = true := by
  have : (bfView g).shieldPl q o.id = true := hs
  simp [SB.dies, ha, hat, hq, this]

theorem shieldPl_live (g : Game) (pl a : Nat) (x : GO) (hx : objById g a = some x) :
    (bfView g).shieldPl pl a = (protPl g pl x.p || !combatSeatInRange g x.p.ctrl pl) := by
  simp [bfView, bfViewB, shieldPlAtt, hx]

end CR.ProtPlayer

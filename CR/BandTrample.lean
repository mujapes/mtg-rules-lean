import CR.BandDmg
/-!
# HOLE CLOSED: trample attacker blocked by a bander. Source by analogy: Gatherer ruling on
"assign as though it weren't blocked" creatures (rulings_text.txt): "If blocked by a creature with banding,
the defending player decides whether or not the damage is assigned as though it weren't blocked".
702.22j moves the CHOICE of assignment to the defending player, "as they choose among any
creatures blocking it"; 702.19b trample still governs what is legal (excess only after lethal
to every blocker). So the legal set = `legal`; only the chooser changes. The defending player
can always keep everything off themselves.
-/
namespace CR

def legalBandedT (a : Attacker) (bs : List Blocker) (blocked : Bool) (x : Assign) : Bool :=
  if a.trample then legal a bs blocked x else legalBanded a bs blocked x

theorem bandT_no_trample (a bs blocked x) (h : a.trample = false) :
    legalBandedT a bs blocked x = legalBanded a bs blocked x := by simp [legalBandedT, h]

/-- trample damage still only reaches the player after lethal to every blocker -/
theorem bandT_lethal_first (a : Attacker) (bs : List Blocker) (x : Assign) (ht : a.trample = true)
    (hb : bs ≠ []) (h : legalBandedT a bs true x = true) (hp : x.toPlayer ≠ 0) :
    (x.toBlockers.zip bs).all (fun (n, b) => n ≥ lethalFor a b) = true := by
  simp only [legalBandedT, ht, ite_true] at h
  exact trample_lethal_first a bs x h hp hb
end CR

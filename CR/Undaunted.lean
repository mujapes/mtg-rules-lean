import CR.CostMod
import CR.Game
/-!
# 702.125 undaunted: a 601.2f cost reduction counted from the live player list

702.125a "This spell costs {1} less to cast for each opponent you have."
702.125b players who have left the game are not counted.
702.125c each instance applies: k instances reduce k per opponent.
The reduction enters the one 601.2f machine (CostMod.total `red`): generic only, never below 0.
Players are the game's seats (index = player number); an opponent is any other seat not lost
(two-player and multiplayer alike; no teams here, 810 Two-Headed Giant is out of scope).
-/
namespace CR.Undaunted
open CR CR.Gm

/-- 702.125b: seats other than `me` still in the game -/
def opps (g : Game) (me : Nat) : Nat :=
  ((List.range g.pls.length).filter fun i => i != me && (g.pls[i]?).any (fun p => !p.lost)).length

/-- 702.125a/c: k instances -/
def red (g : Game) (me k : Nat) : Nat := k * opps g me

def undauntedTotal (g : Game) (me k : Nat) (base : Cost) (adds : List Cost) (incr otherRed : Nat) : Cost :=
  total base adds incr (otherRed + red g me k)

/-- colored mana is never reduced (601.2f) -/
theorem keeps_colored (g me k base adds incr r) :
    (undauntedTotal g me k base adds incr r).colored = (addAll base adds).colored := rfl

/-- each opponent takes off exactly k generic (until 0) -/
theorem generic_eq (g me k base adds incr r) :
    (undauntedTotal g me k base adds incr r).generic = (addAll base adds).generic + incr - (r + k * opps g me) := rfl

/-- 702.125b: a player who has left the game is not an opponent any more -/
theorem lost_not_counted (g : Game) (me i : Nat) (p : SB.Pl) (hi : g.pls[i]? = some p) (hl : p.lost = true) :
    i ∉ (List.range g.pls.length).filter (fun j => j != me && (g.pls[j]?).any (fun p => !p.lost)) := by
  simp [hi, hl]

/-- no opponents left (or no instances): no reduction -/
theorem zero_inst (g me base adds incr r) :
    undauntedTotal g me 0 base adds incr r = total base adds incr r := by
  simp [undauntedTotal, red]

/-- 702.125c: two instances reduce twice as much as one -/
theorem instances_add (g : Game) (me a b : Nat) : red g me (a + b) = red g me a + red g me b := by
  simp [red, Nat.add_mul]

/-- the caster is never their own opponent -/
theorem self_not_counted (g : Game) (me : Nat) :
    me ∉ (List.range g.pls.length).filter (fun j => j != me && (g.pls[j]?).any (fun p => !p.lost)) := by
  simp

end CR.Undaunted

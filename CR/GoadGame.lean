import CR.GameRules
import CR.Goad
/-!
# 701.15 goad in the whole-game loop

`Goad.lean` counted goad requirements for one creature in isolation. Here goad is ordinary
data for the declaration gate: each (creature c, goader p) in force adds the two 701.15b/c
requirements "c attacks" and "c attacks something not controlled/protected by p" to the
508.1d requirements of the state. Nothing else changes, so `GameRules.rules_game_ok` covers it.

THEOREMS
* `all_obeyed`   : a declaration obeying as many requirements as there are obeys each one;
* `goad_attacks` : if some legal attack obeys every requirement (other requirements included),
                   the accepted attack has every goaded creature attacking a non-goader;
* `goad_legal`   : goad never forces an attack a restriction forbids (101.2, 508.1d).
-/
namespace CR.GoadGame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.DeclGate

/-- the player an attacked target belongs to (506.2): player, planeswalker controller, protector -/
def whoOf (s : FC) (t : ATgt) : Option Nat := defOf s.cc.c.ps.s.g s.cc.prot t

def goadReqs (s : FC) (gd : List (Nat × Nat)) : List (ADecl → Bool) :=
  gd.flatMap fun cp =>
    [fun as => as.any (·.1 == cp.1),
     fun as => as.any fun x => x.1 == cp.1 && whoOf s x.2 != some cp.2]

def withGoad (D : DRules) (goads : FC → List (Nat × Nat)) : DRules :=
  { D with aReqs := fun s => D.aReqs s ++ goadReqs s (goads s) }

theorem all_obeyed {Dt : Type} (reqs : List (Dt → Bool)) (d : Dt)
    (h : Req.count reqs d = reqs.length) : ∀ q ∈ reqs, q d = true := by
  unfold Req.count at h
  intro q hq
  exact List.length_filter_eq_length_iff.mp h q hq

/-- THEOREM (701.15b/c + 508.1d): every goaded creature attacks a player other than its goader,
whenever that is possible together with every other requirement -/
theorem goad_attacks (D : DRules) (goads : FC → List (Nat × Nat)) (s : FC) (as c : ADecl)
    (h : gate (withGoad D goads) s (.attack as) = true)
    (hc : c ∈ atkCands (withGoad D goads) s) (hl : D.aRestr s c = true)
    (hall : Req.count (attackRequirements (withGoad D goads) s) c = (attackRequirements (withGoad D goads) s).length) :
    ∀ cp ∈ goads s, as.any (fun x => x.1 == cp.1 && whoOf s x.2 != some cp.2) = true := by
  have hm := accepted_max (withGoad D goads) s as c h hc hl hall
  have ha := all_obeyed _ _ hm
  intro cp hcp
  apply ha
  apply List.mem_append_left
  apply List.mem_append_left
  simp only [withGoad, goadReqs, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨cp, hcp, by simp⟩

/-- THEOREM (101.2): restrictions still win over goad -/
theorem goad_legal (D : DRules) (goads : FC → List (Nat × Nat)) (s : FC) (as : ADecl)
    (h : gate (withGoad D goads) s (.attack as) = true) : D.aRestr s as = true :=
  (accepted_legal (withGoad D goads) s as []).1 h

end CR.GoadGame

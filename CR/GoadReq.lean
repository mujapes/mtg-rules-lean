import CR.Goad
import CR.Require
/-!
# goad (701.15b) as data for the general 508.1d rule
Each goader g of creature c contributes two requirements on a whole declaration d:
"c attacks", "c attacks a player other than g". Their count on d = Goad.obeyed of c's choice.
-/
namespace CR.Goad
open CR

def goadReqs (ctl : Nat → Nat) (c : Nat) (gs : List Nat) : List (List (Nat × ATgt) → Bool) :=
  (gs.map fun _ => fun d => (CR.tgtOf d c).isSome) ++
  (gs.map fun g => fun d => match CR.tgtOf d c with | some t => t.who ctl != g | none => false)

theorem goadReqs_count (ctl : Nat → Nat) (c : Nat) (gs : List Nat) (d : List (Nat × ATgt)) :
    Req.count (goadReqs ctl c gs) d = obeyed ctl gs (CR.tgtOf d c) := by
  unfold Req.count goadReqs obeyed
  cases h : CR.tgtOf d c with
  | none => simp [List.filter_map, h]
  | some t =>
    simp only [List.filter_append, List.length_append, List.filter_map, List.length_map]
    congr 1
    · simp [h]
    · simp [Function.comp_def, h]; congr 1; apply List.filter_congr; intro x _; by_cases q : ATgt.who ctl t = x; · simp [q]
      · have q2 : x ≠ ATgt.who ctl t := fun e => q e.symm; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; omega

/-- 508.1d on goad: if the creature can legally attack a non-goader, it must attack one -/
theorem goad_must (ctl : Nat → Nat) (c : Nat) (gs : List Nat) (legal : List (Nat × ATgt) → Bool)
    (cands : List (List (Nat × ATgt))) (d e : List (Nat × ATgt)) (t : ATgt)
    (hd : Req.maxOK legal (goadReqs ctl c gs) cands d = true) (he : e ∈ cands) (hl : legal e = true)
    (ht : CR.tgtOf e c = some t) (hng : t.who ctl ∉ gs) :
    obeyed ctl gs (CR.tgtOf d c) = 2 * gs.length := by
  have hall : Req.count (goadReqs ctl c gs) e = (goadReqs ctl c gs).length := by
    rw [goadReqs_count, ht]
    have : gs.filter (· != t.who ctl) = gs := by
      apply List.filter_eq_self.mpr; intro x hx; simp; intro q; exact hng (q ▸ hx)
    simp [obeyed, this, goadReqs]
  have := Req.all_if_possible legal _ cands d e hd he hl hall
  rw [goadReqs_count] at this; rw [this]; simp [goadReqs]; omega
end CR.Goad

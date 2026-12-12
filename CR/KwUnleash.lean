import CR.KwEntHook
/-!
# R70: 702.98a (unleash, first ability: chosen) as an entry hook (Game.entH, KwEntHook) on the loop's own resolve path (moveStackObj).
Card data: ext 73 rows [spellId, 1] (row present = controller chose the counter). Leaf; the hook only adds counters to the new permanent.
-/
namespace CR.KwUnleash
open CR CR.Gm CR.GameValidStack CR.CounterLoop CR.KwEntHook

def tag : Nat := 73

/-- the N of the resolving object's card row (0 if none) -/
def nV (ext : Nat → List (List Int)) (o : GO) : Nat :=
  match (ext tag).find? (fun r => r.head? == some ((o.p.id : Nat) : Int)) with
  | none => 0
  | some r => (r.getD 1 0).toNat

/-- 702.98a: enters with N counters of kind 0 -/
def hook (_a _ph : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : SB.Perm) : SB.Perm :=
  { p with ctrs := p.ctrs ++ List.replicate (nV ext o) 0 }

/-- THEOREM on the loop (R9: the rule is the game's own entry code, no installed hook): for every game,
every resolving permanent spell's new permanent gets exactly the N counters of kind 0 of this rule, as one
block of the counters the entry rules add -/
theorem loop (g : Game) (o : GO) : List.replicate (nV g.ext o) 0 <:+: (newP g o).ctrs := by
  rw [newP_ctrs]
  exact ⟨(baseP g o).ctrs ++ List.replicate (EntR.impNV g.altp g.ext o.p.id o.p.name) 4 ++ List.replicate (EntR.nOf g.ext 71 o.p.name) 4 ++ List.replicate (EntR.nOf g.ext 72 o.p.name) 0, _,
    by simp only [EntR.addC, List.append_assoc]; rfl⟩

/-- no card row: the hook changes nothing -/
theorem none_id (g : Game) (o : GO) (h : (g.ext tag).find? (fun r => r.head? == some ((o.p.id : Nat) : Int)) = none)
    (p : SB.Perm) : hook g.altp g.phyl g.ext o p = p := by
  simp [hook, nV, h]

/-- the hook touches only the counters (tapped/loyalty/id unchanged) -/
theorem only_ctrs (a ph : List (Nat × Nat)) (e : Nat → List (List Int)) (o : GO) (p : SB.Perm) :
    (hook a ph e o p).tapped = p.tapped ∧ (hook a ph e o p).loyalty = p.loyalty ∧ (hook a ph e o p).id = p.id :=
  ⟨rfl, rfl, rfl⟩

end CR.KwUnleash

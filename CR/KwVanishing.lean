import CR.KwEntHook
/-!
# R70: 702.63a (vanishing N, first ability) as an entry hook (Game.entH, KwEntHook) on the loop's own resolve path (moveStackObj).
Card data: ext 71 rows [cardName, N]. Leaf; the hook only adds counters to the new permanent.
-/
namespace CR.KwVanishing
open CR CR.Gm CR.GameValidStack CR.CounterLoop CR.KwEntHook

def tag : Nat := 71

/-- the N of the resolving object's card row (0 if none) -/
def nV (ext : Nat → List (List Int)) (o : GO) : Nat :=
  match (ext tag).find? (fun r => r.head? == some ((o.p.name : Nat) : Int)) with
  | none => 0
  | some r => (r.getD 1 0).toNat

/-- 702.63a: enters with N counters of kind 4 -/
def hook (_a _ph : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : SB.Perm) : SB.Perm :=
  { p with ctrs := p.ctrs ++ List.replicate (nV ext o) 4 }

/-- THEOREM 702.63a on the loop: for every game with the hook installed, every resolving permanent spell's
new permanent has exactly N more kind-4 counters than without the hook -/
theorem loop (g : Game) (o : GO) (hH : g.entH = hook) :
    (newP g o).ctrs =
      (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn).ctrs
        ++ List.replicate (nV g.ext o) 4 := by
  simp only [newP, entS, ↓reduceIte, hH, hook]

/-- no card row: the hook changes nothing -/
theorem none_id (g : Game) (o : GO) (h : (g.ext tag).find? (fun r => r.head? == some ((o.p.name : Nat) : Int)) = none)
    (p : SB.Perm) : hook g.altp g.phyl g.ext o p = p := by
  simp [hook, nV, h]

/-- the hook touches only the counters (tapped/loyalty/id unchanged) -/
theorem only_ctrs (a ph : List (Nat × Nat)) (e : Nat → List (List Int)) (o : GO) (p : SB.Perm) :
    (hook a ph e o p).tapped = p.tapped ∧ (hook a ph e o p).loyalty = p.loyalty ∧ (hook a ph e o p).id = p.id :=
  ⟨rfl, rfl, rfl⟩

end CR.KwVanishing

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

/-- THEOREM 702.98a on the loop: for every game with the hook installed, every resolving permanent spell's
new permanent has exactly N more kind-0 counters than without the hook -/
theorem loop (g : Game) (o : GO) (hH : g.entH = hook) :
    (newP g o).ctrs =
      (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn).ctrs
        ++ List.replicate (nV g.ext o) 0 := by
  simp only [newP, entS, ↓reduceIte, hH, hook]

/-- no card row: the hook changes nothing -/
theorem none_id (g : Game) (o : GO) (h : (g.ext tag).find? (fun r => r.head? == some ((o.p.id : Nat) : Int)) = none)
    (p : SB.Perm) : hook g.altp g.phyl g.ext o p = p := by
  simp [hook, nV, h]

/-- the hook touches only the counters (tapped/loyalty/id unchanged) -/
theorem only_ctrs (a ph : List (Nat × Nat)) (e : Nat → List (List Int)) (o : GO) (p : SB.Perm) :
    (hook a ph e o p).tapped = p.tapped ∧ (hook a ph e o p).loyalty = p.loyalty ∧ (hook a ph e o p).id = p.id :=
  ⟨rfl, rfl, rfl⟩

end CR.KwUnleash

import CR.CovW3_K15
/-!
# W3 K15 (second leaf): a Saga enters with lore counters (715.3a, 715.3b, 702.155b)

W3b hub: the resolving-permanent-spell entry hook (Game.entH, applied by Game.entS) now also sets the
lore counters the permanent enters with (like loyalty and the counters of Perm.ctrs): card data for
"this Saga enters with a lore counter on it" (715.3a) and, with read ahead, "as this Saga enters,
choose a number between one and its final chapter number; it enters with that many" (715.3b,
702.155b; the choice is an input read from the extension store, ext tag 65: rows [card id, number]).
-/
namespace CR.CovW3_K15b
open CR CR.Gm CR.GameValid CR.GameValidAll CR.CovW3_K15

def raTag : Nat := 65
def fReadAhead : Nat := 245

/-- the final chapter number (715.2d): the greatest chapter number among its chapter instances -/
def finalCh (kwp : List (Nat × Nat)) : Nat := (kwp.filter (·.1 == kwChapter)).foldl (fun m v => max m v.2) 0

/-- the read-ahead choice for card id i: the recorded number clamped to 1 .. final chapter number -/
def raPick (ext : Nat → List (List Int)) (i fin : Nat) : Nat :=
  match ((ext raTag).filter (fun r => r.head? == some (i : Int))).getLast? with
  | some [_, n] => max 1 (min n.toNat fin)
  | _ => 1

/-- 715.3a/715.3b (card data for the entry hook): a Saga with chapter abilities enters with one lore
counter, or with read ahead the chosen number -/
def sagaEnt : List (Nat × Nat) → List (Nat × Nat) → (Nat → List (List Int)) → GO → SB.Perm → SB.Perm :=
  fun _ _ ext o p =>
    if p.kwp.any (·.1 == kwChapter) then
      { p with lore := p.lore + (if p.kwp.any (·.1 == fReadAhead) then raPick ext o.p.id (finalCh p.kwp) else 1) }
    else p

/-- THEOREM (715.3a): (R9: the game's own entry rule, every game) a resolving Saga spell with
chapter abilities and without read ahead enters the battlefield with exactly one more lore counter -/
theorem saga_enters_one (g : Game) (o : GO) (p : SB.Perm)
    (hc : p.kwp.any (·.1 == kwChapter) = true) (hr : p.kwp.any (·.1 == fReadAhead) = false) :
    (entS g o .battlefield p).lore = p.lore + 1 := by
  unfold kwChapter at hc; unfold fReadAhead at hr; rw [entS_lore]; simp [EntR.loreAdd, hc, hr]

/-- THEOREM (715.3b, 702.155b): with read ahead it enters with the chosen number of lore counters,
which is between 1 and its final chapter number (when that is at least 1) -/
theorem saga_enters_ra (g : Game) (o : GO) (p : SB.Perm)
    (hc : p.kwp.any (·.1 == kwChapter) = true) (hr : p.kwp.any (·.1 == fReadAhead) = true) :
    (entS g o .battlefield p).lore = p.lore + raPick g.ext o.p.id (finalCh p.kwp) ∧
    1 ≤ raPick g.ext o.p.id (finalCh p.kwp) ∧ (1 ≤ finalCh p.kwp → raPick g.ext o.p.id (finalCh p.kwp) ≤ finalCh p.kwp) := by
  refine ⟨by unfold kwChapter at hc; unfold fReadAhead at hr; rw [entS_lore]; simp [EntR.loreAdd, hc, hr]; rfl, ?_, ?_⟩
  · unfold raPick; split <;> omega
  · intro hf; unfold raPick; split <;> omega

/-- THEOREM (702.155c): read ahead twice is read ahead once (the rule reads only whether an instance exists) -/
theorem ra_redundant (p : SB.Perm) (k : Nat) :
    ({ p with kwp := (fReadAhead, k) :: p.kwp }.kwp.any (·.1 == fReadAhead)) =
    ({ p with kwp := (fReadAhead, k) :: (fReadAhead, k) :: p.kwp }.kwp.any (·.1 == fReadAhead)) := by
  simp

end CR.CovW3_K15b

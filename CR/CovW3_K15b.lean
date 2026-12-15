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

/-- 715.2d: read live chapter instances, including layer-six changes. -/
def liveFinalChapter (g : Game) (o : GO) : Nat :=
  finalCh (kwP6 g o)

/-- 715.2e: a chapter ability is a final chapter ability when its
symbol includes the greatest current chapter number. -/
def isFinalChapter (g : Game) (o : GO) (chapter : Nat) : Bool :=
  (kwP6 g o).contains (kwChapter, chapter) && chapter == liveFinalChapter g o

private theorem foldMax_bound (chapters : List (Nat × Nat)) (start : Nat) :
    start ≤ chapters.foldl (fun highest entry => max highest entry.2) start := by
  induction chapters generalizing start with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldMax_member (chapters : List (Nat × Nat)) (start : Nat) (entry : Nat × Nat)
    (member : entry ∈ chapters) :
    entry.2 ≤ chapters.foldl (fun highest item => max highest item.2) start := by
  induction chapters generalizing start with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldMax_bound _ _)
    · exact ih _ later

theorem liveFinalChapter_bounds (g : Game) (o : GO) (chapter : Nat)
    (member : (kwChapter, chapter) ∈ kwP6 g o) : chapter ≤ liveFinalChapter g o := by
  exact foldMax_member _ 0 _ (List.mem_filter.mpr ⟨member, by simp⟩)

theorem liveFinalChapter_none (g : Game) (o : GO)
    (absent : ∀ chapter, (kwChapter, chapter) ∉ kwP6 g o) : liveFinalChapter g o = 0 := by
  have noChapters : ((kwP6 g o).filter (·.1 == kwChapter)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry mem
    rcases entry with ⟨flag, chapter⟩
    by_cases matching : flag = kwChapter
    · subst flag
      exact False.elim (absent chapter mem)
    · simp [matching]
  simp [liveFinalChapter, finalCh, noChapters]

theorem isFinalChapter_spec (g : Game) (o : GO) (chapter : Nat) :
    isFinalChapter g o chapter = true ↔
      (kwChapter, chapter) ∈ kwP6 g o ∧ chapter = liveFinalChapter g o := by
  simp [isFinalChapter]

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
theorem saga_enters_one (g : Game) (o : GO) (p : SB.Perm) (up : faceDownEntry g o = false)
    (hc : p.kwp.any (·.1 == kwChapter) = true) (hr : p.kwp.any (·.1 == fReadAhead) = false) :
    (entS g o .battlefield p).lore = p.lore + 1 := by
  unfold kwChapter at hc; unfold fReadAhead at hr; rw [entS_lore _ _ _ up]; simp [EntR.loreAdd, hc, hr]

/-- THEOREM (715.3b, 702.155b): with read ahead it enters with the chosen number of lore counters,
which is between 1 and its final chapter number (when that is at least 1) -/
theorem saga_enters_ra (g : Game) (o : GO) (p : SB.Perm) (up : faceDownEntry g o = false)
    (hc : p.kwp.any (·.1 == kwChapter) = true) (hr : p.kwp.any (·.1 == fReadAhead) = true) :
    (entS g o .battlefield p).lore = p.lore + raPick g.ext o.p.id (finalCh p.kwp) ∧
    1 ≤ raPick g.ext o.p.id (finalCh p.kwp) ∧ (1 ≤ finalCh p.kwp → raPick g.ext o.p.id (finalCh p.kwp) ≤ finalCh p.kwp) := by
  refine ⟨by unfold kwChapter at hc; unfold fReadAhead at hr; rw [entS_lore _ _ _ up]; simp [EntR.loreAdd, hc, hr]; rfl, ?_, ?_⟩
  · unfold raPick; split <;> omega
  · intro hf; unfold raPick; split <;> omega

/-- 715.3b and 702.155b: an entry choice made for the original card
is the choice read by the replacement for the newly allocated identity. -/
theorem readAhead_choice_follows_move (before moved : Game) (old final : Nat) (origin : Zone)
    (choice : Int)
    (event : moved.evs.getLast? = some (.zone old before.fresh origin .battlefield))
    (selected : ((before.ext raTag).filter (fun row => row.head? == some (old : Int))).getLast? =
      some [(old : Int), choice]) :
    raPick (entryChoiceInput before moved).ext before.fresh final =
      max 1 (min choice.toNat final) := by
  simp only [raTag] at selected
  simp [entryChoiceInput, event, raPick, raTag, selected, List.filter_append, List.getLast?_append]

/-- THEOREM (702.155c): read ahead twice is read ahead once (the rule reads only whether an instance exists) -/
theorem ra_redundant (p : SB.Perm) (k : Nat) :
    ({ p with kwp := (fReadAhead, k) :: p.kwp }.kwp.any (·.1 == fReadAhead)) =
    ({ p with kwp := (fReadAhead, k) :: (fReadAhead, k) :: p.kwp }.kwp.any (·.1 == fReadAhead)) := by
  simp

end CR.CovW3_K15b

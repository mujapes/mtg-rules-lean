import CR.ReplGame
/-!
# Core item 2, round 6 step 1: combat damage through the game's rows WITH state (614-616, 510.2)

Every combat damage event reads the game's stored replacement rows (ext 70, `ReplGame.stored`) from the
CURRENT game (the game after the step's earlier damage events), stateful ones included ("prevent the next N",
one-shot rows), lifted to damage replacements (`unP`, tags above every card-data row: 614.5 per row).
After the event the rows that applied write back through the SAME write-back as the effect step
(`ReplGame.wbG`: an amount shield shrinks by what it prevented, a used one-shot row goes), the card data's
own rows through Game.repW as before (`DmgLoop.wbG`, card-data part of the trace only).
BRIDGE (`primGR_norows`): with no stored row, the event is exactly the old `primRD`.
-/
namespace CR.ReplDmg
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame

/-- the game's stored rows as replacements of a damage primitive from source `src`, tags shifted by `off` -/
def gRows (off src : Nat) (h : Game) : List (Rep Prim) := (stored h).map (unP off src)

/-- the card-data part of a trace (tags below `off`) -/
def trC (off : Nat) (tr : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := tr.filter (fun t => decide (t.1 < off))

/-- the game-row part of a trace, tags shifted back to the store's (3 * position) -/
def trG (off : Nat) (tr : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  (tr.filter (fun t => decide (off ≤ t.1))).map (fun t => (t.1 - off, t.2))

/-- the write-back of one combat damage event: game rows (ext 70), card-data records (ext 40), and (R8, 615.13)
one "damage was prevented" event per prevention row that prevented some of it -/
def wbB (src : Nat) (q : Prim) (off : Nat) (tr : List (Nat × Nat × Nat)) (h : Game) : Game :=
  ReplGame.prevLog h (.prim src q) (trG off tr) (ReplGame.wbG (trG off tr) (Gm.wbG (trC off tr) h))   -- R8 615.13: prevention events

/-- 510.2 / 614-616: ONE combat damage event through the card data's rows for its source and the game's
stored rows (all of them, read from the current game); the rows that applied write back; then the event's
results (120.3) -/
def primGR (sp : SB.Perm) (pick : List (Rep Prim) → Prim → Nat) (xs : List (Rep Prim)) (src : Nat) (h : Game) (q : Prim) : Game :=
  if (stored h).isEmpty then primRD sp pick xs src h q else
  if nullP q then h else
  match (replace pick (xs ++ gRows (offOf xs) src h) q).1 with
  | none => wbB src q (offOf xs) (replTrace pick (xs ++ gRows (offOf xs) src h) q) h
  | some q' => primD sp src (wbB src q (offOf xs) (replTrace pick (xs ++ gRows (offOf xs) src h) q) h) q'

/-- BRIDGE: no row stored on the game: the old per-event step -/
theorem primGR_norows (sp pick xs src) (h : Game) (q : Prim) (hn : stored h = []) :
    primGR sp pick xs src h q = primRD sp pick xs src h q := by
  unfold primGR; rw [hn]; rfl

/-- THEOREM (510.2 / 616.1 / 615.7 on the game): with rows stored, the event is `replace` on the card data's
rows followed by the game's stored rows, and both kinds write back -/
theorem primGR_rows (sp pick xs src) (h : Game) (q : Prim) (hs : (stored h).isEmpty = false) (hq : nullP q = false) :
    primGR sp pick xs src h q =
      match (replace pick (xs ++ gRows (offOf xs) src h) q).1 with
      | none => wbB src q (offOf xs) (replTrace pick (xs ++ gRows (offOf xs) src h) q) h
      | some q' => primD sp src (wbB src q (offOf xs) (replTrace pick (xs ++ gRows (offOf xs) src h) q) h) q' := by
  unfold primGR; rw [hs, hq]; rfl

theorem wbB_dkeeps (src q off tr) (h : Game) : DKeeps h (wbB src q off tr h) := by
  unfold wbB ReplGame.prevLog
  refine (wbG_dkeeps (trC off tr) h).trans ?_
  unfold ReplGame.wbG; split <;> split
  all_goals first | exact DKeeps.refl _ | exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩

theorem primGR_dkeeps (sp pick xs src) (h : Game) (q : Prim) : DKeeps h (primGR sp pick xs src h q) := by
  unfold primGR; split
  · exact primRD_dkeeps _ _ _ _ _ _
  · split
    · exact DKeeps.refl h
    · split
      · exact wbB_dkeeps _ _ _ _ h
      · exact (wbB_dkeeps _ _ _ _ h).trans (primD_dkeeps _ _ _ _)

/-- the write-back only changes the extension store -/
theorem wbB_eq (src q off tr) (h : Game) : ∃ e ev, wbB src q off tr h = { h with ext := e, evs := ev } := by
  unfold wbB ReplGame.prevLog ReplGame.wbG Gm.wbG
  split <;> split <;> split <;> exact ⟨_, _, rfl⟩

/-- the write-back changes only the two replacement tags of the extension store (70 rows, 40 card data) -/
theorem wbB_ext (src q off tr) (h : Game) (s : Nat) (h1 : s ≠ rTag) (h2 : s ≠ repTag) : (wbB src q off tr h).ext s = h.ext s := by
  unfold wbB ReplGame.prevLog ReplGame.wbG Gm.wbG
  split <;> split <;> split <;> simp [h1, h2]

theorem foldl_max_ge : ∀ (xs : List (Rep Prim)) (m : Nat),
    m ≤ xs.foldl (fun m r => max m (r.tag + 1)) m ∧ ∀ x ∈ xs, x.tag < xs.foldl (fun m r => max m (r.tag + 1)) m
  | [], m => ⟨Nat.le_refl _, by simp⟩
  | y :: ys, m => by
    have ih := foldl_max_ge ys (max m (y.tag + 1))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, ?_⟩
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)) ih.1
    · exact ih.2 x hx

/-- THEOREM (614.5 in combat): a stored row never shares a tag with a card-data row -/
theorem gRows_tags (xs : List (Rep Prim)) (src : Nat) (h : Game) :
    ∀ x ∈ xs, ∀ r ∈ gRows (offOf xs) src h, x.tag ≠ r.tag := by
  intro x hx r hr
  obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
  have := (foldl_max_ge xs 0).2 x hx
  unfold unP offOf; simp only; omega

end CR.ReplDmg

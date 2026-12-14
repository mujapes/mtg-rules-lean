import CR.ExtStore
/-!
# 104.2b / 104.3e / 104.4c: an effect wins, loses or draws the game (R38, GAPS 352)

* `EffI.lose who` (core, GameValidP2.loseRun): every player in `who g` gets the lost flag at once
  (104.3e); objects are untouched; a lost player then leaves by the existing 800.4a machinery.
* 104.2b "pl wins the game" = every other player loses (`winE pl`, 104.2a, and 104.3h's range of
  influence is the caller's `who`).
* 104.4c "the game is a draw": tag-14 record (ExtStore.put, BookOnly), `isDraw` reads it.
-/
namespace CR.EffWinLose
open CR CR.Gm CR.GameValid

def mark (ps : List SB.Pl) (pl : Nat) : List SB.Pl := ps.modify pl fun p => { p with lost := true }

theorem fold_get : ∀ (ws : List Nat) (ps : List SB.Pl) (q : Nat),
    (ws.foldl mark ps)[q]? = if q ∈ ws then (ps[q]?).map (fun p => { p with lost := true }) else ps[q]?
  | [], ps, q => by simp
  | w :: ws, ps, q => by
    rw [List.foldl_cons, fold_get ws (mark ps w) q]
    by_cases hw : q = w
    · subst hw; by_cases h2 : q ∈ ws <;> simp [mark, h2, List.getElem?_modify, Option.map_map] <;> cases ps[q]? <;> rfl
    · have : w ≠ q := fun e => hw e.symm
      by_cases h2 : q ∈ ws <;> simp [mark, h2, hw, List.getElem?_modify, this]

/-- 104.3e: a player named by the effect has lost -/
theorem lose_lost (who : Game → List Nat) (g : Game) (q : Nat) (hq : q ∈ who g) (p : SB.Pl) (hp : g.pls[q]? = some p) :
    ((EffI.lose who).run g).pls[q]? = some { p with lost := true } := by
  show ((who g).foldl mark g.pls)[q]? = _
  rw [fold_get]; simp [hq, hp]

/-- other players are unaffected -/
theorem lose_other (who : Game → List Nat) (g : Game) (q : Nat) (hq : q ∉ who g) :
    ((EffI.lose who).run g).pls[q]? = g.pls[q]? := by
  show ((who g).foldl mark g.pls)[q]? = _
  rw [fold_get]; simp [hq]

/-- no object moves or changes; players count unchanged -/
theorem lose_objs (who : Game → List Nat) (g : Game) : ((EffI.lose who).run g).objs = g.objs := rfl

/-- 104.2b: pl wins = every other player loses -/
def winE (pl : Nat) : EffI := .lose fun g => (List.range g.pls.length).filter (· ≠ pl)

theorem win_others (pl : Nat) (g : Game) (q : Nat) (hne : q ≠ pl) (p : SB.Pl) (hp : g.pls[q]? = some p) :
    ((winE pl).run g).pls[q]? = some { p with lost := true } := by
  refine lose_lost _ _ _ ?_ _ hp; have := (List.getElem?_eq_some_iff.1 hp).1; simp [this, hne]

theorem win_self (pl : Nat) (g : Game) : ((winE pl).run g).pls[pl]? = g.pls[pl]? :=
  lose_other _ g pl (by simp)

/-- 104.4c: the game is a draw -/
def drawTag : Nat := 14
def isDraw (g : Game) : Bool := !(g.ext drawTag).isEmpty
def drawE : EffI := .book (fun g => Ext.put g drawTag []) (Ext.put_book drawTag (fun _ => []))

/-- The empty row denotes a draw for the game. Scoped draws record the
affected seats in a separate row format under the same tag. -/
def globalDraw (g : Game) : Bool := (g.ext drawTag).contains []

def scopedDrawE (who : Game → List Nat) : EffI :=
  .book (fun g => Ext.put g drawTag (-1 :: (who g).map (fun (pl : Nat) => (pl : Int))))
    (Ext.put_book drawTag _)

theorem globalDraw_recorded (g : Game) : globalDraw (drawE.run g) = true := by
  simp [globalDraw, drawE, EffI.run, Ext.put]

theorem scopedDraw_preserves_global (who : Game → List Nat) (g : Game) :
    globalDraw ((scopedDrawE who).run g) = globalDraw g := by
  simp [globalDraw, scopedDrawE, EffI.run, Ext.put]

theorem scopedDraw_pls (who : Game → List Nat) (g : Game) :
    ((scopedDrawE who).run g).pls = g.pls := rfl

theorem draw_ends (g : Game) : isDraw (drawE.run g) = true := by
  simp [isDraw, drawE, EffI.run, Ext.put]
theorem draw_pls (g : Game) : (drawE.run g).pls = g.pls := rfl

end CR.EffWinLose

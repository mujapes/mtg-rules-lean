import CR.Game
/-!
# Card-moving keyword actions outside the battlefield: 701.17 mill, 701.9 discard

* 701.17a mill N: the top N cards of the library go to the graveyard, one at a time here
          (simultaneity of the batch is fine: each card is its own new object and event)
* 701.17b milling more cards than the library has mills all of them; an empty library is
          NOT a draw, so no 704.5b loss flag (unlike drawG in GameTurnLoop)
* 701.9a  discard: a card in its owner's hand goes to the graveyard
* 400.7  each moved card is a new object with one zone event
Top of library = first library object of that player in list order (same as drawL).
-/
namespace CR.Gm
open CR

def isZ (z : Zone) (pl : Nat) (o : GO) : Bool := o.zone == z && holderOf o == pl

/-- move the first object satisfying `q` to zone `z` as new object `f`. -/
def firstTo (q : GO → Bool) (z : Zone) (f : Nat) : List GO → Option (List GO × Event)
  | [] => none
  | o :: os =>
    if q o then some ({ o with zone := z, p := ({ o.p with id := f, ctrl := zctl o z, ts := f }).reborn } :: os, .zone o.p.id f o.zone z)   -- W1: 613.7d timestamp on entering z
    else (firstTo q z f os).map fun r => (o :: r.1, r.2)

private def firstMoveLastKnown (g : Game) : Event → List SB.Perm
  | .zone old _ .battlefield _ =>
    match objById g old with
    | some source => if onBf source then [lastKnownPerm g source] else []
    | none => []
  | _ => []

def finishFirstMove (g : Game) (z : Zone) (result : List GO × Event) : Game :=
  { g with objs := result.1, fresh := g.fresh + 1, evs := g.evs ++ [result.2],
           lki := g.lki ++ firstMoveLastKnown g result.2,
           ext := if z = .graveyard then descentExt g.tbase g.cleanups g.ext result.1 [result.2] else g.ext }

@[simp] theorem finishFirstMove_objs (g : Game) (z : Zone) (result : List GO × Event) :
    (finishFirstMove g z result).objs = result.1 := rfl

@[simp] theorem finishFirstMove_fresh (g : Game) (z : Zone) (result : List GO × Event) :
    (finishFirstMove g z result).fresh = g.fresh + 1 := rfl

@[simp] theorem finishFirstMove_evs (g : Game) (z : Zone) (result : List GO × Event) :
    (finishFirstMove g z result).evs = g.evs ++ [result.2] := rfl

theorem finishFirstMove_lki_battlefield (g : Game) (z : Zone) (objects : List GO)
    (source : GO) (found : objById g source.p.id = some source) (battlefield : onBf source = true) :
    (finishFirstMove g z (objects, .zone source.p.id g.fresh .battlefield z)).lki =
      g.lki ++ [lastKnownPerm g source] := by
  simp [finishFirstMove, firstMoveLastKnown, found, battlefield]

def moveFirst (q : GO → Bool) (z : Zone) (g : Game) : Game :=
  match firstTo q z g.fresh g.objs with
  | none => g
  | some result => finishFirstMove g z result

def mill (pl : Nat) : Nat → Game → Game
  | 0, g => g
  | n + 1, g => mill pl n (moveFirst (isZ .library pl) .graveyard g)

def discardReceiptTag : Nat := 153

/-- Only a discard action can register this permission. The receipt names
the resulting graveyard object, so another zone change ends permission. -/
def recordDiscardAt (start : Nat) (after : Game) (player id : Nat) : Game :=
  { after with ext := fun tag =>
    if tag = discardReceiptTag then
      match after.evs[start]? with
      | some (.zone old new .hand .graveyard) =>
        if old = id then
          after.ext tag ++ [[Int.ofNat player, Int.ofNat new]]
        else after.ext tag
      | _ => after.ext tag
    else after.ext tag }

def recordDiscard (before after : Game) (player id : Nat) : Game :=
  recordDiscardAt before.evs.length after player id

@[simp] theorem recordDiscard_same (g : Game) (player id : Nat) :
    recordDiscard g g player id = g := by
  simp [recordDiscard, recordDiscardAt]

def wasDiscardedThisTurn (g : Game) (player id : Nat) : Bool :=
  g.ext discardReceiptTag |>.contains [Int.ofNat player, Int.ofNat id]

def discard (g : Game) (pl i : Nat) : Game :=
  recordDiscard g (moveFirst (fun o => o.p.id == i && isZ .hand pl o) .graveyard g) pl i

/-! ## Theorems (all states) -/

theorem firstTo_length (q z f) : ∀ (l : List GO) r, firstTo q z f l = some r → r.1.length = l.length
  | [], _, h => by simp [firstTo] at h
  | o :: os, r, h => by
    unfold firstTo at h
    split at h
    · cases h; simp
    · cases hd : firstTo q z f os with
      | none => simp [hd] at h
      | some r' => simp [hd] at h; subst h; simp [firstTo_length q z f os r' hd]

/-- 400.7: moving cards never changes how many objects exist. -/
theorem moveFirst_count (q z) (g : Game) : (moveFirst q z g).objs.length = g.objs.length := by
  unfold moveFirst; split
  · rfl
  · rename_i r h; exact firstTo_length q z g.fresh g.objs r h

theorem mill_count (pl : Nat) : ∀ n (g : Game), (mill pl n g).objs.length = g.objs.length
  | 0, _ => rfl
  | n + 1, g => by simp only [mill]; rw [mill_count pl n, moveFirst_count]

theorem moveFirst_pls (q z) (g : Game) : (moveFirst q z g).pls = g.pls := by
  unfold moveFirst; split <;> rfl

/-- 701.17b: milling never marks a player as having drawn from an empty library. -/
theorem mill_no_loss (pl : Nat) : ∀ n (g : Game), (mill pl n g).pls = g.pls
  | 0, _ => rfl
  | n + 1, g => by simp only [mill]; rw [mill_no_loss pl n, moveFirst_pls]

/-- nothing to move: no change at all (empty library, or the card is not in that hand). -/
theorem moveFirst_none (q z) (g : Game) (h : firstTo q z g.fresh g.objs = none) : moveFirst q z g = g := by
  simp [moveFirst, h]

/-- each moved card is one fresh object and one zone event. -/
theorem moveFirst_event (q z) (g : Game) (r) (h : firstTo q z g.fresh g.objs = some r) :
    (moveFirst q z g).fresh = g.fresh + 1 ∧ (moveFirst q z g).evs = g.evs ++ [r.2] := by
  simp [moveFirst, h]

end CR.Gm

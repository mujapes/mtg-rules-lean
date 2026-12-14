import CR.Events

namespace CR.StickerTrace

/-- Extension store tag for placed stickers. -/
def tag : Nat := 80

/-- An ability-sticker value with a negative second field references
a printed ability instance. Nonnegative values retain the keyword format. -/
def printedAbilityRef (template field : Int) : Option (Nat × Nat) :=
  if template ≥ 0 ∧ field < 0 then
    some (template.toNat, (-field - 1).toNat)
  else none

/-- A sticker stays on a card entering a public zone. Phasing keeps its holder. -/
def keepsStickers : Zone → Bool
  | .hand | .library | .outside => false
  | _ => true

def followMove (holder : Int) : Event → Int
  | .zone old new _ dest =>
    if holder == (old : Int) then (if keepsStickers dest then (new : Int) else -1) else holder
  | _ => holder

/-- The current holder of a sticker, after following zone changes since placement.
Legacy rows rely on the game’s nonreused object IDs and start at the beginning of the log. -/
def holder (events : List Event) (r : List Int) : Int :=
  (events.drop (r.getD 7 0).toNat).foldl followMove (r.getD 3 (-1))

/-- Restart a holder trace at the boundary between the main log and a
separately recorded transition, retaining its timestamp and name position. -/
def rebase (cursor : Nat) (target : Int) (row : List Int) : List Int :=
  match row with
  | owner :: id :: kind :: _ :: timestamp :: a :: b :: metadata =>
    [owner, id, kind, target, timestamp, a, b, (cursor : Int), 2] ++ metadata.drop 2
  | _ => row

/-- Appending events that do not move objects leaves every sticker holder unchanged. -/
theorem holder_append (events extra : List Event) (r : List Int)
    (keeps : ∀ event ∈ extra, ∀ i, followMove i event = i) :
    holder (events ++ extra) r = holder events r := by
  have foldKeeps : ∀ (tail : List Event) (i : Int),
      (∀ event ∈ tail, ∀ j, followMove j event = j) → tail.foldl followMove i = i := by
    intro tail
    induction tail with
    | nil => intro i _; rfl
    | cons event tail ih =>
      intro i same
      rw [List.foldl_cons, same event (by simp)]
      exact ih i (fun e mem => same e (List.mem_cons_of_mem _ mem))
  unfold holder
  rw [List.drop_append, List.foldl_append]
  exact foldKeeps _ _ (fun e mem => keeps e (List.mem_of_mem_drop mem))

end CR.StickerTrace

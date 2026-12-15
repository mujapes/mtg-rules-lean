import CR.GameValidP3
/-!
# Extension points of the rules machine (item 0, 12-09): store, events, effects, special actions

New rule features no longer add a field/constructor to a core type. They use:
* `Game.ext tag : List (List Int)`: records of the feature, rows of Ints (object ids, players,
  amounts, flags) under a tag the feature's leaf module owns (registry below). No invariant of the
  loop reads `ext`; every operation that does not name it keeps it (`{ g with ... }`).
* `Event.ext tag args`: events of the feature (trigger patterns match them like any event).
* `EffI.gen h b hh hb`: an effect = in-place object change `h` (Kept: id, zone, token, owner,
  controller stay) + bookkeeping `b` (BookOnly). Every loop invariant is proved once for all of them.
* `Rules.sa k : SAct` taken by the loop input `FIn.sa pl k`: a special action (116.2) with a
  legality predicate and a Kept change + new ext records; proved once for all (sactC_ok).

Tag registry (one line per tag; a new feature takes the next number):
* 1: 708.9 revealed face-down objects (CR/RevealLoop): rows [id, owner, name] when the card is available
* 2: 107.4f Phyrexian life choice (CR/KwCompleatedLoop.phyCh): rows [pl, w, u, b, r, g, c]
* 3-14: see kernel/notes/ext-tags.md
* 20: 702.176a impending paid (GameSpell.impEnt/impRec, CR/KwImpendingLoop.impPaidTag): rows [object id]
* 21: 702.176a impending card data (GameSpell.impN): rows [card name, alt cost index, N time counters]
* 22: 702.190b sneak card data (CR/KwSneak.sneakCardTag): rows [card name, alt cost index]
* 23: 702.190b sneak cast record (CR/KwSneak.sneakTgtTag): rows [spell id, target kind, target] (writer still open: defender lives in CC)
-/
namespace CR.Ext
open CR CR.Gm CR.GameValid

/-- the records under a tag -/
def get (g : Game) (tag : Nat) : List (List Int) := g.ext tag

/-- add a row under a tag -/
def put (g : Game) (tag : Nat) (row : List Int) : Game :=
  { g with ext := fun t => if t = tag then g.ext t ++ [row] else g.ext t }

/-- emit an extension event -/
def emit (g : Game) (tag : Nat) (args : List Int) : Game := { g with evs := g.evs ++ [.ext tag args] }

theorem get_put (g : Game) (tag : Nat) (row : List Int) : get (put g tag row) tag = get g tag ++ [row] := by
  simp [get, put]

theorem get_put_other (g : Game) (tag t : Nat) (row : List Int) (h : t ≠ tag) : get (put g tag row) t = get g t := by
  simp [get, put, h]

/-- adding records / emitting events is bookkeeping: every invariant about the board holds -/
theorem put_book (tag : Nat) (row : Game → List Int) : BookOnly (fun g => put g tag (row g)) :=
  fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
theorem emit_book (tag : Nat) (args : Game → List Int) : BookOnly (fun g => emit g tag (args g)) :=
  fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- the identity object change is Kept -/
theorem kept_id : Kept (fun o : GO => o) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- a generic effect keeps the extension store's other tags if its bookkeeping does -/
theorem gen_run (h : Game → GO → GO) (b : Game → Game) (hh hb) (g : Game) :
    (EffI.gen h b hh hb).run g = { b g with objs := g.objs.map (h g) } := rfl

end CR.Ext

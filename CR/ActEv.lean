import CR.GameValidP3
/-!
# W3: completion events of keyword actions (Event.ext 62 [verb code, actor, amount])

A keyword action that other abilities trigger on ("whenever you scry / surveil / shuffle / blight",
"whenever a permanent explores / connives", 701.22d, 701.25d, 701.24e, 701.44b, 701.50f, 701.62b,
701.68d) logs ONE event after its process, whatever of it was possible; an action of amount 0 that the
rules say does not happen (701.22b scry 0, 701.25c surveil 0) logs nothing. Verb codes (tag 62, shared
with CovW3_K21's evolves 1, trains 2, exploits 3): 10 scry, 11 surveil, 12 explore, 13 shuffle,
14 amass, 15 connive, 16 manifest dread, 17 blight, 18 waterbend, 20 library search.
-/
namespace CR.ActEv
open CR CR.Gm CR.GameValid

def evTag : Nat := 62

/-- log the completion event of verb `code` by `actor` with amount n; nothing when n = 0 -/
def actEv (code actor n : Nat) : EffI :=
  if n = 0 then .prims 0 [] else
  .book (fun g => { g with evs := g.evs ++ [.ext evTag [(code : Int), (actor : Int), (n : Int)]] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem actEv_run (code actor n : Nat) (g : Game) :
    (actEv code actor n).run g = if n = 0 then g else { g with evs := g.evs ++ [.ext evTag [(code : Int), (actor : Int), (n : Int)]] } := by
  unfold actEv; split <;> rfl

theorem actEv_objs (code actor n : Nat) (g : Game) : ((actEv code actor n).run g).objs = g.objs ∧ ((actEv code actor n).run g).fresh = g.fresh := by
  rw [actEv_run]; split <;> exact ⟨rfl, rfl⟩

/-- the action's event is the last event logged, after everything the process did (n > 0) -/
theorem actEv_last (code actor n : Nat) (g : Game) (h : n ≠ 0) :
    ((actEv code actor n).run g).evs = g.evs ++ [.ext evTag [(code : Int), (actor : Int), (n : Int)]] := by
  rw [actEv_run, if_neg h]

end CR.ActEv

import CR.GameValidStackP4
/-!
# 603.6d, 122.6 on the loop: "enters tapped" / "enters with counters" are part of the entering event (R34)

603.6d: "[This permanent] enters tapped" / "enters with ..." is a static ability whose effect occurs as
part of the event that puts the permanent onto the battlefield, not a triggered ability. On the loop
(GameValidStackP3.moveStackObj, the resolution of a permanent spell) the replacement data
`Game.entT` / `Game.entP1` (614.12) is applied inside the one zone change: the new object is already
tapped and already has its +1/+1 counters (122.6: put on it as it enters), and the only event the
resolution adds is the zone change itself: no separate "becomes tapped" or counter event that could
trigger anything, and nothing is left waiting.
-/
namespace CR.EntersAsPart
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (603.6d, 614.1d, 614.12): "enters tapped / with counters" modifies the entering event itself (a replacement
effect, not a trigger): no event besides the zone change -/
theorem one_event (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    (moveStackObj g t .battlefield).evs = g.evs ++ [.zone t g.fresh .stack .battlefield] := by
  unfold moveStackObj; rw [hf]

/-- THEOREM (603.6d, 122.6): the permanent is on the battlefield already tapped if an "enters tapped"
effect applies, and already with the +1/+1 counters it enters with -/
theorem enters_as (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hH : EntR.sneakTgtV g.ext o.p.id = none) :   -- R9: no sneak defender row (sneak taps it)
    ∃ o' ∈ (moveStackObj g t .battlefield).objs, o'.zone = .battlefield ∧ o'.p.id = g.fresh ∧
      o'.p.tapped = g.entT o ∧ o'.p.plus = g.entP1 o := by
  unfold moveStackObj; rw [hf]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_, ?_, ?_⟩ <;>
    simp [entS, entO, Game.entH, EntR.allH_tapped, EntR.sneakH_eq, hH, SB.Perm.clrF, SB.Perm.setF, SB.Perm.printed]

end CR.EntersAsPart

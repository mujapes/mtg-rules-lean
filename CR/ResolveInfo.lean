import CR.GameValidP3
/-!
# 608.2c/d/h, 611.2d, 603.5: information and choices while an effect resolves (R24)

On the loop's effect language (`EffI.run`):
* 608.2h/611.2d  a number read from the game (`EffI.look r k`) is read ONCE, when that part of
          the effect is applied: what the rest does is fixed by that value, whatever it changes
          afterwards (look_once, look_fixed); a variable of a continuous effect is the same reading
* 608.2c  instructions run in the order written (seq_order); a later instruction sees the game
          the earlier one left (seq_sees)
* 608.2d/603.5  a choice is made while the effect is applied (`EffI.choose`): the option taken is
          the player's recorded pick if it is legal now, else the first possible one, else the
          default (choose_pick, choose_illegal); "may"/"unless" is such a choice: an optional
          trigger goes on the stack regardless and the choice happens on resolution
          (may_nothing: picking "no" does nothing)
-/
namespace CR.ResolveInfo
open CR CR.Gm CR.GameValid

/-- 608.2h: the value is read from the game at the moment that part is applied -/
theorem look_once (r : Game → Nat) (k : Nat → EffI) (g : Game) : (EffI.look r k).run g = (k (r g)).run g := rfl

/-- 608.2h/611.2d: once read, the value fixes the rest; a later change of the game does not change
which instruction follows (two games with the same reading run the same instruction) -/
theorem look_fixed (r : Game → Nat) (k : Nat → EffI) (g g' : Game) (h : r g = r g') :
    (EffI.look r k).run g = (k (r g')).run g := by rw [look_once, h]

/-- 608.2h after an earlier instruction: the reading is taken from the game the earlier part left -/
theorem look_after (a : EffI) (r : Game → Nat) (k : Nat → EffI) (g : Game) :
    (EffI.seq a (.look r k)).run g = (k (r (a.run g))).run (a.run g) := rfl

/-- 608.2c: in the order written -/
theorem seq_order (a b : EffI) (g : Game) : (EffI.seq a b).run g = b.run (a.run g) := rfl

/-- 608.2c: three instructions: each sees what the previous left -/
theorem seq_sees (a b c : EffI) (g : Game) :
    (EffI.seq a (.seq b c)).run g = c.run (b.run (a.run g)) ∧
    (EffI.seq (.seq a b) c).run g = (EffI.seq a (.seq b c)).run g := ⟨rfl, rfl⟩

/-- 608.2d: the player's choice is read while the effect is applied -/
theorem choose_run (pl k : Nat) (imp : Bool) (d n : Nat) (f : Game → Nat → Bool) (o : Nat → EffI) (g : Game) :
    (EffI.choose pl k imp d n f o).run g = (o (pickC g pl k imp d n f)).run g := rfl

/-- 608.2d: a recorded pick that is possible now is the option taken -/
theorem choose_pick (pl k : Nat) (imp : Bool) (d n : Nat) (f : Game → Nat → Bool) (o : Nat → EffI) (g : Game)
    (hn : g.picks (pl, k) < n) (hf : f g (g.picks (pl, k)) = true) :
    (EffI.choose pl k imp d n f o).run g = (o (g.picks (pl, k))).run g := by
  rw [choose_run]; unfold pickC; simp [hn, hf]

/-- 608.2d: an impossible pick (when impossible options are not allowed) is not taken: the first
possible option is, else the default -/
theorem choose_illegal (pl k : Nat) (d n : Nat) (f : Game → Nat → Bool) (o : Nat → EffI) (g : Game)
    (hf : f g (g.picks (pl, k)) = false) :
    (EffI.choose pl k false d n f o).run g = (o (((List.range n).find? (f g)).getD d)).run g := by
  rw [choose_run]; unfold pickC; simp [hf]

/-- the option taken is always possible, unless no option is possible (then the default) -/
theorem choose_possible (pl k : Nat) (d n : Nat) (f : Game → Nat → Bool) (g : Game) :
    f g (pickC g pl k false d n f) = true ∨ (pickC g pl k false d n f = d ∧ ∀ i < n, f g i = false) := by
  unfold pickC
  by_cases h : (g.picks (pl, k) < n && (false || f g (g.picks (pl, k)))) = true
  · rw [if_pos h]; left; simp at h; exact h.2
  · rw [if_neg h]
    cases hfd : (List.range n).find? (f g) with
    | some i => left; exact List.find?_some hfd
    | none =>
      right; refine ⟨rfl, fun i hi => ?_⟩
      have := List.find?_eq_none.1 hfd i (List.mem_range.2 hi); simpa using this

/-- 603.5: "you may": option 0 = do nothing, option 1 = the instruction; choosing not to does nothing -/
def mayE (pl k : Nat) (e : EffI) : EffI := .choose pl k false 0 2 (fun _ _ => true) (fun i => if i = 1 then e else .prims 0 [])

theorem may_nothing (pl k : Nat) (e : EffI) (g : Game) (h : g.picks (pl, k) = 0) : (mayE pl k e).run g = g := by
  unfold mayE; rw [choose_pick _ _ _ _ _ _ _ _ (by omega) rfl, h]; rfl

theorem may_do (pl k : Nat) (e : EffI) (g : Game) (h : g.picks (pl, k) = 1) : (mayE pl k e).run g = e.run g := by
  unfold mayE; rw [choose_pick _ _ _ _ _ _ _ _ (by omega) rfl, h]; rfl

end CR.ResolveInfo

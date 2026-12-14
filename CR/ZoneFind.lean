import CR.GameMain
/-!
# 400.7 exceptions: finding the new object

400.7 makes a moved object a new object. 400.7h-j: other parts of the effect that moved it can
still find it. In the loop that is `EffI.bind e k`: `k` receives the id the moved card gets.
-/
namespace CR.ZoneFind
open CR CR.Gm CR.GameValid CR.GameMain

/-- 400.7j: when "move card t to zone z" moves something, the new object is in zone z with the
fresh id -/
theorem move_finds_new (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) (hzo : z ≠ .outside)
    (hx : ∃ x ∈ g.objs, (fun o => o.zone != .stack && (canMoveCard z o && o.p.id == t)) x = true) :
    ∃ y ∈ ((EffI.move t z).run g).objs, y.p.id = g.fresh ∧ y.zone = z := by
  obtain ⟨r, hr, y, hy, hyi, hyz⟩ := firstTo_hit _ z g.fresh g.objs hx
  simp only [EffI.run, if_neg (show ¬(z = Zone.stack ∨ z = Zone.outside) from fun e => e.elim hz hzo), moveFirst, hr]
  rcases entZ_cases z g { g with objs := r.1, fresh := g.fresh + 1, evs := g.evs ++ [r.2] } with e | e <;> rw [e]
  · exact ⟨y, hy, hyi, hyz⟩
  · exact ⟨entFix g y, List.mem_map_of_mem hy, by simpa using hyi, by simpa using hyz⟩

/-- 400.7j: the rest of the effect ("that card") is run with exactly that new id -/
theorem bind_gets_new (e : EffI) (k : Nat → EffI) (g : Game) :
    (EffI.bind e k).run g = (k g.fresh).run (e.run g) := rfl

end CR.ZoneFind

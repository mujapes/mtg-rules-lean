import CR.SeatOKP2
/-!
# W1c K24: control-changing entry replacement on the loop's resolution path (Game.entC, entCtl)

A resolving permanent spell enters the battlefield through `moveStackObj`. The W1c hub pass applies a
control-changing entry replacement (616.1b: "it enters under [that object's controller's] control")
FIRST, as the new object is made (Game.entC names the object whose controller gets it), then the other
entry hooks (entO: tapped, counters; entS: resolving-spell data), which never change the controller.
The seat invariant (Seats: every controller is a seated player) holds for every such replacement
(SeatOKP2.leaveStack_seats, generalised in the same pass). Quantified over every game and spell.
-/
namespace CR.CovW1c_K24
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- SCHEMA (616.1b, 110.2): with a control-changing entry replacement whose object x is in the game, the
permanent the spell becomes enters under x's controller, whatever the other entry modifications
(tapped, counters, resolving-spell hooks) do; without one it enters under the spell's controller -/
theorem enters_under (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ y ∈ (moveStackObj g t .battlefield).objs, y.zone = .battlefield ∧ y.p.id = g.fresh ∧
      y.p.ctrl = entCtl g o .battlefield ∧
      (∀ s x, g.entC o = some s → g.objs.find? (fun x => x.p.id == s) = some x → y.p.ctrl = x.p.ctrl) ∧
      (g.entC o = none → y.p.ctrl = o.p.ctrl) := by
  have hz : o.zone = .stack := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  unfold moveStackObj; rw [hf]
  have hc : (entS g o .battlefield (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn)).ctrl = entCtl g o .battlefield := by
    rw [entS_ctrl, entO_ctrl]; simp
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_, hc, ?_, ?_⟩
  · simp [entO, entS]
  · intro s x hs hx; rw [hc]; unfold entCtl; simp [hs, hx]
  · intro hn; rw [hc, entCtl_none g o _ hn]; simp [zctl, hz]

/-- SCHEMA (616.1b with the seat rule 102/800.4): whatever control-changing entry replacements card
data installs, every object's controller stays a seated player through a spell's resolution -/
theorem seats_kept {n : Nat} (s : WG) (t : Nat) (z : Zone) (h : SeatOK.Seats n s.g) :
    SeatOK.Seats n (leaveStack s t z).g :=
  SeatOK.leaveStack_seats s t z h

end CR.CovW1c_K24

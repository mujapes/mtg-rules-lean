import CR.EmblemLoop
/-!
# 109.4, 109.4c: who controls an object, on the loop's zone moves and emblems (R36)

* 109.4 "Only objects on the stack or on the battlefield have a controller. Objects that are neither on the
  stack nor on the battlefield aren't controlled by any player. See rule 108.4. There are six exceptions..."
* 109.4c "An emblem is controlled by the player who puts it into the command zone."
The loop keeps one controller field per object (Perm.ctrl). Every zone move (GameCards.firstTo, the
loop's moveFirst / draw / mill / discard / leave) writes it with Gm.zctl: off the stack and battlefield it is
the owner, i.e. no player other than the owner is recorded (400.3/108.3: whose zone it is), and between the
stack and the battlefield it is kept (a resolving permanent spell enters under its controller, 608.3a).
-/
namespace CR.ControllerRule
open CR CR.Gm CR.GameValid

/-- THEOREM (109.4): moved into any zone but the stack or the battlefield, an object records its owner as
controller: no other player controls it there -/
theorem off_stack_bf (o : GO) (z : Zone) (h1 : z ≠ .battlefield) (h2 : z ≠ .stack) : zctl o z = o.owner := by
  unfold zctl; simp [h1, h2]

/-- THEOREM (109.4, 608.3a): moving between the stack and the battlefield keeps the controller -/
theorem stack_bf_keeps (o : GO) (z : Zone) (hz : z = .battlefield ∨ z = .stack)
    (ho : o.zone = .battlefield ∨ o.zone = .stack) : zctl o z = o.p.ctrl := by
  unfold zctl
  have a : (z == .battlefield || z == .stack) = true := by rcases hz with h | h <;> simp [h]
  have b : (o.zone == .battlefield || o.zone == .stack) = true := by rcases ho with h | h <;> simp [h]
  simp [a, b]

/-- THEOREM (109.4, 108.4): coming from any other zone (hand, library, graveyard, exile, command) onto the
stack or battlefield, the zone move records its owner as controller (a later control rule, e.g. the
caster of a spell or 110.2a "under pl's control", is applied by the step that does the move) -/
theorem from_elsewhere (o : GO) (z : Zone) (h1 : o.zone ≠ .battlefield) (h2 : o.zone ≠ .stack) :
    zctl o z = o.owner := by
  unfold zctl; simp [h1, h2]

/-- THEOREM (109.4c): "pl gets an emblem" puts a command-zone object owned and controlled by pl -/
theorem emblem_controller (g : Game) (pl : Nat) :
    ∃ e ∈ ((EffI.emblem pl).run g).objs, e.zone = .command ∧ e.owner = pl ∧ e.p.ctrl = pl ∧ e.emblem = true :=
  ⟨emblemNew pl g.fresh, by simp [EffI.run, emblemG], rfl, rfl, rfl, rfl⟩

end CR.ControllerRule

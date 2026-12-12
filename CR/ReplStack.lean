import CR.ReplGame
/-!
# Core item 2, round 6 step 2: a spell leaving the stack is an event of the one step (614.6, 614.12, 616.1b)

A resolving spell (608.2n, 608.3) or a countered one (701.6a) moves from the stack: event
`.move t .stack z {}` offered to `ReplGame.replG` on the game's rows. The outcome:
* a move to another zone z' (614.6: "instead put it into ..."), except the stack / outside the game, which a
  spell leaving the stack cannot be sent to by a replacement (it would not leave; OWN CALL, HOLES R6);
* the entry modifications of a permanent spell entering (614.1c/614.12: tapped, +1/+1 counters 122.6;
  616.1b: under a player's control, as a layer-2 row of the layer store, like the effect step's entE);
* replaced by nothing or by another kind: the spell still leaves as written (608.2n / 701.6a say it is put
  there; a replacement cannot keep it on the stack; OWN CALL, HOLES R6).
The rows that applied write back (one-shot rows go, ReplGame.wbG).
-/
namespace CR.ReplStack
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame

def okZ (z : Zone) : Bool := !(z == .stack || z == .outside)

/-- the spell object is on the stack (only then is there a move to replace) -/
def onSt (g : Game) (t : Nat) : Bool := g.objs.any (fun o => o.p.id == t && o.zone == .stack)

/-- the outcome of a spell's move off the stack: (destination, entry modifications) -/
def outZ (g : Game) (t : Nat) (z : Zone) : Zone × EntM :=
  if onSt g t then
    match replG g (.move t .stack z {}) with
    | some (.move _ _ z' m) => if okZ z' then (z', m) else (z, {})
    | _ => (z, {})
  else (z, {})

/-- the game after the write-back of the rows that applied to the move -/
def outG (g : Game) (t : Nat) (z : Zone) : Game :=
  { g with ext := if onSt g t then (ReplGame.wbG (traceG g (.move t .stack z {})) g).ext else g.ext }
/-- 614.1c / 614.12: the entry modifications reach the entering permanent through the game's own entry
machinery (Game.entT / entP1, read by entO as the spell enters): for the duration of the move only -/
def hookG (g : Game) (t : Nat) (m : EntM) : Game :=
  { g with entT := fun o => g.entT o || (o.p.id == t && m.tap),
           entP1 := fun o => g.entP1 o + (if o.p.id == t then m.p1 else 0) }

/-- after the move: the entry hooks are the game's again; 616.1b "enters under player pl's control" is a
layer-2 row of the layer store for the new object `n` (like the effect step's entE / ctlRow) -/
def fin (g0 : Game) (m : EntM) (g : Game) : Game :=
  if 0 < m.ctl then { g with entT := g0.entT, entP1 := g0.entP1, ext := (ctlRow g0.fresh (m.ctl - 1) g).ext }
  else { g with entT := g0.entT, entP1 := g0.entP1 }

/-- fin changes only the entry hooks and the extension store -/
theorem fin_eq (g0 : Game) (m : EntM) (g : Game) : ∃ e, fin g0 m g = { g with entT := g0.entT, entP1 := g0.entP1, ext := e } := by
  unfold fin; split
  · exact ⟨_, rfl⟩
  · exact ⟨g.ext, rfl⟩

@[simp] theorem hookG_nil (g : Game) (t : Nat) : hookG g t {} = g := by
  unfold hookG; cases g; simp only [Game.mk.injEq, and_true, true_and]
  constructor <;> funext o <;> simp

theorem okZ_ne (z : Zone) (h : okZ z = true) : z ≠ .stack ∧ z ≠ .outside := by
  cases z <;> simp_all [okZ]

theorem outZ_ok (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) (ho : z ≠ .outside) :
    (outZ g t z).1 ≠ .stack ∧ (outZ g t z).1 ≠ .outside := by
  unfold outZ; split
  · split
    · split
      · rename_i h; exact okZ_ne _ h
      · exact ⟨hz, ho⟩
    · exact ⟨hz, ho⟩
  · exact ⟨hz, ho⟩

theorem outZ_ne_stack (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) : (outZ g t z).1 ≠ .stack := by
  unfold outZ; split
  · split
    · split
      · rename_i h; exact (okZ_ne _ h).1
      · exact hz
    · exact hz
  · exact hz

/-- BRIDGE: no row of the game applies to the move: the spell goes where it would go, nothing changes -/
theorem outZ_none (g : Game) (t : Nat) (z : Zone) (h : ∀ r ∈ rows g, r.applies (.move t .stack z {}) = false) :
    outZ g t z = (z, {}) ∧ outG g t z = g := by
  have hr : replG g (.move t .stack z {}) = some (.move t .stack z {}) := repl_none _ _ _ h
  refine ⟨?_, ?_⟩
  · unfold outZ; split
    · rw [hr]; simp only
      split <;> rfl
    · rfl
  · unfold outG; split
    · unfold ReplGame.wbG traceG; rw [traceF_none _ _ _ _ (cands_nil _ _ h)]; rfl
    · rfl

/-- no spell object under t on the stack: no event, nothing changes -/
theorem out_absent (g : Game) (t : Nat) (z : Zone) (h : onSt g t = false) : outZ g t z = (z, {}) ∧ outG g t z = g := by
  unfold outZ outG; rw [h]; exact ⟨rfl, rfl⟩

end CR.ReplStack

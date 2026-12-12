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

/-- the outcome of a spell's move off the stack: (destination, entry modifications) -/
def outZ (g : Game) (t : Nat) (z : Zone) : Zone × EntM :=
  match replG g (.move t .stack z {}) with
  | some (.move _ _ z' m) => if okZ z' then (z', m) else (z, {})
  | _ => (z, {})

/-- the game after the write-back of the rows that applied to the move -/
def outG (g : Game) (t : Nat) (z : Zone) : Game := ReplGame.wbG (traceG g (.move t .stack z {})) g

/-- 614.1c / 614.12 / 616.1b: the entry modifications on the new object `n` (only when it is on the battlefield) -/
def entMods (m : EntM) (n : Nat) (g : Game) : Game :=
  let g1 := { g with objs := g.objs.map fun x =>
    if x.p.id == n && onBf x then { x with p := { x.p with tapped := x.p.tapped || m.tap, plus := x.p.plus + m.p1 } } else x }
  if 0 < m.ctl ∧ g.objs.any (fun x => x.p.id == n && onBf x) then ctlRow n (m.ctl - 1) g1 else g1

theorem okZ_ne (z : Zone) (h : okZ z = true) : z ≠ .stack ∧ z ≠ .outside := by
  cases z <;> simp_all [okZ]

theorem outZ_ok (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) (ho : z ≠ .outside) :
    (outZ g t z).1 ≠ .stack ∧ (outZ g t z).1 ≠ .outside := by
  unfold outZ; split
  · split
    · rename_i h; exact okZ_ne _ h
    · exact ⟨hz, ho⟩
  · exact ⟨hz, ho⟩

/-- BRIDGE: no row of the game applies to the move: the spell goes where it would go, nothing changes -/
theorem outZ_none (g : Game) (t : Nat) (z : Zone) (h : ∀ r ∈ rows g, r.applies (.move t .stack z {}) = false) :
    outZ g t z = (z, {}) ∧ outG g t z = g := by
  have hr : replG g (.move t .stack z {}) = some (.move t .stack z {}) := repl_none _ _ _ h
  refine ⟨?_, ?_⟩
  · unfold outZ; rw [hr]; simp only
    have : okZ z = true ∨ okZ z = false := by cases okZ z <;> simp
    split <;> rfl
  · unfold outG ReplGame.wbG traceG; rw [traceF_none _ _ _ _ (cands_nil _ _ h)]; rfl

@[simp] theorem entMods_nil (n : Nat) (g : Game) : entMods {} n g = g := by
  unfold entMods; simp only [Nat.lt_irrefl, false_and, ite_false]
  cases g; simp only [Game.mk.injEq, and_true]
  apply List.map_id''; intro x; split <;> simp only [Bool.or_false, Nat.add_zero]

theorem outG_eq (g : Game) (t : Nat) (z : Zone) : ∃ e, outG g t z = { g with ext := e } := by
  unfold outG ReplGame.wbG; split
  · exact ⟨g.ext, rfl⟩
  · exact ⟨_, rfl⟩

/-- entMods keeps ids, zones, tokens and everything but tapped / +1/+1 counters / the layer store -/
theorem entMods_ids (m : EntM) (n : Nat) (g : Game) :
    (entMods m n g).objs.map (fun o => (o.p.id, o.zone, o.token, o.owner, o.p.ctrl)) = g.objs.map (fun o => (o.p.id, o.zone, o.token, o.owner, o.p.ctrl)) ∧
    (entMods m n g).fresh = g.fresh ∧ (entMods m n g).pls = g.pls ∧ (entMods m n g).evs = g.evs := by
  unfold entMods
  have h1 : ({ g with objs := g.objs.map fun x =>
      if x.p.id == n && onBf x then { x with p := { x.p with tapped := x.p.tapped || m.tap, plus := x.p.plus + m.p1 } } else x } : Game).objs.map
        (fun o => (o.p.id, o.zone, o.token, o.owner, o.p.ctrl)) = g.objs.map (fun o => (o.p.id, o.zone, o.token, o.owner, o.p.ctrl)) := by
    simp only [List.map_map]; apply List.map_congr_left; intro x _; simp only [Function.comp]; split <;> rfl
  split
  · exact ⟨h1, rfl, rfl, rfl⟩
  · exact ⟨h1, rfl, rfl, rfl⟩

end CR.ReplStack

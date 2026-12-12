import CR.CounterLoop
/-!
# W1 K07: 613.7d an object receives a timestamp at the time it enters a zone

The loop's clock is the object counter `Game.fresh` (attaching, 613.7e, and turning face up,
613.7f, already stamp with it). W1: every zone change the loop makes stamps the new object with the
clock value it is created with (its new id): the battlefield mover `moveBf`, the any-zone mover
`firstTo` (draw, mill, discard, search, move, put onto the battlefield; the turn draw drawL is firstTo), the spell mover `moveTo` and the stack mover
`moveStackObj` (a resolving spell). Quantified over every game, object and zone.
-/
namespace CR.CovW1_K07
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- 613.7d for moveBf: the new object's timestamp is the clock at its entry -/
theorem moveBf_stamp (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    ∃ x ∈ (moveBf g t z).objs, x.p.id = g.fresh ∧ x.zone = z ∧ x.p.ts = g.fresh :=
⟨{ o with zone := z, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o z, ts := g.fresh }).reborn }, by simp [moveBf, hf], by simp, rfl, by simp⟩

/-- 613.7d for firstTo (every non-battlefield-source zone change of the effect language) -/
theorem firstTo_stamp (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO) r, firstTo q z f l = some r → ∃ y ∈ r.1, y.p.id = f ∧ y.zone = z ∧ y.p.ts = f
  | [], r, h => by simp [firstTo] at h
  | o :: os, r, h => by
    unfold firstTo at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self .., by simp, rfl, by simp⟩
    · cases hr : firstTo q z f os with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h; cases h
        obtain ⟨y, hy, h1, h2, h3⟩ := firstTo_stamp q z f os r' hr
        exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩

theorem moveFirst_stamp (q : GO → Bool) (z : Zone) (g : Game) (h : moveFirst q z g ≠ g) :
    ∃ y ∈ (moveFirst q z g).objs, y.p.id = g.fresh ∧ y.zone = z ∧ y.p.ts = g.fresh := by
  unfold moveFirst at *
  cases hr : firstTo q z g.fresh g.objs with
  | none => rw [hr] at h; exact absurd rfl h
  | some r => exact firstTo_stamp q z g.fresh g.objs r hr

/-- 613.7d for a resolving spell (moveStackObj): the permanent or card it becomes is stamped as it enters -/
theorem moveStack_stamp (g : Game) (t : Nat) (z : Zone) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (moveStackObj g t z).objs, x.p.id = g.fresh ∧ x.zone = z ∧ x.p.ts = g.fresh := by
  refine ⟨_, CR.CounterLoop.moveStack_obj g t z o hf, ?_, rfl, ?_⟩
  · by_cases hz : z = .battlefield
    · simp [entS, entO, hz]
    · simp only [entCopyZ_off _ _ _ _ hz, entS, entO, hz, if_false]; unfold nrmP; split <;> simp [wear]
  · by_cases hz : z = .battlefield
    · simp [entS, entO, hz]
    · simp only [entCopyZ_off _ _ _ _ hz, entS, entO, hz, if_false]; unfold nrmP; split <;> simp [wear]


/-- 613.7d for moveTo (a spell that leaves the stack without resolving into the battlefield path, and
finishSpell's move): stamped as it enters -/
theorem moveTo_stamp (g : Game) (o : GO) (z : Zone) :
    ∃ x ∈ (moveTo g o z).objs, x.p.id = g.fresh ∧ x.zone = z ∧ x.p.ts = g.fresh :=
  ⟨{ o with zone := z, p := ({ o.p with id := g.fresh, ctrl := zctl o z, ts := g.fresh }).reborn }, by simp [moveTo], by simp, rfl, by simp⟩

/-- 613.7d for a token as it is created (it enters the battlefield): stamped with the clock -/
theorem create_stamp (g : Game) (p : SB.Perm) :
    ∃ x ∈ (create g p).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧ x.p.ts = g.fresh :=
  ⟨tokE g p, by simp [create], by simp [tokE, tokO, entO], rfl, by simp [tokE, tokO, entO]⟩

/-- 613.7d for a card brought in from outside the game (400.11b): stamped as it enters -/
theorem newOut_stamp (c : GO) (pl : Nat) (z : Zone) (n : Nat) : (newOut c pl z n).p.ts = n ∧ (newOut c pl z n).p.id = n := by
  simp [newOut]
end CR.CovW1_K07

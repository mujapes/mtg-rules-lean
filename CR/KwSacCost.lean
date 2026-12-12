import CR.KwSearchLoop
import CR.GameValidStackP4
/-!
# "Sacrifice this permanent" as an activation cost on the loop; 702.71 transfigure (R29, GAPS 334)

R29 hub: `Gm.Ab.sacC` marks "sacrifice this permanent" in an activated ability's cost (602.2b,
601.2h, 701.21a). `Gm.activate` pays it after the taps, crew and loyalty parts (`sacSelf`): the
source goes to its owner's graveyard as a new object with a zone event (400.7, Gm.moveBf; exile
with a finality counter, 122.1h); a token so moved is removed at once (704.5d, OWN CALL
HOLES-FILLED R29-1: the state-based check would remove it before anyone gets priority). The ability
is already on the stack as (src, 2k+1) and resolves independently of its source (113.7a).
* sac_gone: after paying, the source is not on the battlefield any more
* sac_event: the zone event battlefield -> graveyard (or exile) is in the log (603.6c/603.10a: "dies"
  and leaves-the-battlefield triggers see it)
* sac_nontoken_card: a nontoken source is in its new zone as a new object (400.7)
* sac_token_gone: a token source no longer exists (704.5d)
* sac_absent: a source that is not on the battlefield pays nothing (the activation itself already
  requires findBf, GameActivate)
* 702.71a transfigure "[cost], Sacrifice this creature: search ... Activate only as a sorcery":
  `tfAb` (the cost), `tfE` (CR/KwSearchLoop, its effect), tf_cost (sacC and sorcery speed).
Transmute 702.53a and cycling-style hand abilities (activated from the hand, "discard this card")
stay OPEN in GAPS 334: activation reads a permanent on the battlefield (findBf).
-/
namespace CR.KwSacCost
open CR CR.Gm CR.GameValid

theorem findBf_none_of (g : Game) (t : Nat) (h : ∀ x ∈ g.objs, x.p.id = t → onBf x = false) : findBf g t = none := by
  unfold findBf; rw [List.find?_eq_none]; intro x hx; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro hi; simp [h x hx hi]

/-- THEOREM (701.21a): after paying the sacrifice cost the source is not on the battlefield -/
theorem sac_gone (g : Game) (src : Nat) (h93 : g.ext 93 = []) : findBf (sacSelf g src true) src = none := by
  apply findBf_none_of
  intro x hx hi
  simp only [sacSelf] at hx
  split at hx
  · rename_i hf; unfold findBf at hf; rw [List.find?_eq_none] at hf
    have := hf x hx; simp only [hi, beq_self_eq_true, Bool.true_and] at this; simpa using this
  · rename_i o hf
    simp only [Game.costZ_nil _ _ _ h93] at hx
    simp only [dropCeased, List.mem_filter] at hx
    have hx := hx.1
    unfold moveBf at hx; rw [hf] at hx
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
    rcases hx with ⟨_, hne⟩ | rfl
    · simp [hi] at hne
    · simp only [onBf]; unfold finZ; split <;> simp

/-- THEOREM (400.7, 603.6c, R10): the move the one step decided (cost record) is logged as one zone event from
the battlefield -/
theorem sac_event_z (g : Game) (src : Nat) (o : GO) (hf : findBf g src = some o) (z : Zone)
    (hz : g.costZ src (finZ o) = some z) :
    (sacSelf g src true).evs = g.evs ++ [.zone src g.fresh .battlefield z] := by
  simp [sacSelf, hf, hz, dropCeased, moveBf]

/-- THEOREM (400.7, 603.6c): the move is logged as one zone event from the battlefield -/
theorem sac_event (g : Game) (src : Nat) (o : GO) (hf : findBf g src = some o) (h93 : g.ext 93 = []) :
    (sacSelf g src true).evs = g.evs ++ [.zone src g.fresh .battlefield (finZ o)] := by
  simp [sacSelf, hf, Game.costZ_nil _ _ _ h93, dropCeased, moveBf]

/-- THEOREM (400.7): a nontoken source is in the graveyard (or exile) as the new object -/
theorem sac_nontoken_card (g : Game) (src : Nat) (o : GO) (hf : findBf g src = some o) (ht : o.token = false) (h93 : g.ext 93 = []) :
    ∃ x ∈ (sacSelf g src true).objs, x.p.id = g.fresh ∧ x.zone = finZ o := by
  refine ⟨{ o with zone := finZ o, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o (finZ o), ts := g.fresh }).reborn }, ?_, by simp, rfl⟩
  simp [sacSelf, hf, Game.costZ_nil _ _ _ h93, dropCeased, moveBf, ceasedTok, ht]

/-- THEOREM (704.5d, OWN CALL R29-1): a token source ceases to exist -/
theorem sac_token_gone (g : Game) (src : Nat) (o : GO) (hf : findBf g src = some o) (ht : o.token = true)
    (h1 : ∀ x ∈ g.objs, x.p.id < g.fresh) (h93 : g.ext 93 = []) :
    ∀ x ∈ (sacSelf g src true).objs, x.p.id ≠ g.fresh := by
  intro x hx he
  simp only [sacSelf, hf, Game.costZ_nil _ _ _ h93, dropCeased, List.mem_filter] at hx
  obtain ⟨hx, hc⟩ := hx
  unfold moveBf at hx; rw [hf] at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact absurd (h1 x hx) (by omega)
  · revert hc; simp only [ceasedTok, ht]; unfold finZ; split <;> simp

/-- a source not on the battlefield: nothing is paid -/
theorem sac_absent (g : Game) (src : Nat) (h : findBf g src = none) : sacSelf g src true = g := by
  simp [sacSelf, h]

/-- 702.71a transfigure: "[cost], Sacrifice this creature: ...; activate only as a sorcery" -/
def tfAb (m : Cost) : Ab := { mana := m, sacC := true, sorc := true }

theorem tf_cost (m : Cost) : (tfAb m).sacC = true ∧ (tfAb m).sorc = true ∧ (tfAb m).mana = m := ⟨rfl, rfl, rfl⟩

end CR.KwSacCost

import CR.GameEff
import CR.GameSpell
/-!
# 702.5 enchant / 303.4 Aura spells

* 303.4a an Aura spell targets what its enchant ability allows (legalT)
* 608.3b/303.4 a resolving Aura spell enters the battlefield attached to its target
         (a new object, 400.7; its timestamp is its entering, 613.7d)
* 608.2b target illegal on resolution: it doesn't resolve, goes to the graveyard (GameTarget fizzle)
* afterwards 704.5m keeps checking it (SBA: unattached/illegal Aura goes)
-/
namespace CR.Gm
open CR

def resolveAura (legalT : Game → Nat → Bool) (g : Game) (sid t : Nat) : Game :=
  match findStack g sid with
  | none => g
  | some o =>
    if !legalT g t then moveTo g o .graveyard
    else
      let g1 := moveTo g o .battlefield
      onObj g1 g.fresh fun x => { x with p := { x.p with attached := some t, ts := g.fresh } }

/-- the Aura enters attached to its target (and carries its entering timestamp) -/
theorem aura_enters_attached (legalT) (g : Game) (sid t : Nat) (o : GO) (hf : findStack g sid = some o)
    (hl : legalT g t = true) :
    ∃ x ∈ (resolveAura legalT g sid t).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧ x.p.attached = some t := by
  simp only [resolveAura, hf, hl, Bool.not_true, Bool.false_eq_true, if_false]
  refine ⟨{ o with zone := .battlefield, p := { ((({ o.p with id := g.fresh, ctrl := zctl o .battlefield }).setF SB.Flag.sick).printed) with attached := some t, ts := g.fresh } }, ?_, rfl, rfl, rfl⟩
  simp only [onObj, moveTo, List.mem_map, List.mem_append, List.mem_singleton]
  exact ⟨_, Or.inr rfl, by simp⟩

/-- 608.2b: illegal target -> the Aura goes to the graveyard, never onto the battlefield -/
theorem aura_fizzles (legalT) (g : Game) (sid t : Nat) (o : GO) (hf : findStack g sid = some o)
    (hl : legalT g t = false) : resolveAura legalT g sid t = moveTo g o .graveyard := by
  simp [resolveAura, hf, hl]

theorem aura_absent (legalT) (g : Game) (sid t : Nat) (hf : findStack g sid = none) : resolveAura legalT g sid t = g := by
  simp [resolveAura, hf]

end CR.Gm

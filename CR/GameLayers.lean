import CR.GameCombatStep
import CR.Layers
/-!
# Layers on the combined game (613: power/toughness are COMPUTED, continuously)

* 613.1/613.4 a permanent's power/toughness = its printed (base) values with every
         applicable continuous effect applied in layer order (7a CDA, 7b set, 7c modify,
         7d switch), timestamps within a layer (613.7) — Layers.chars
* 611.3a continuous effects from static abilities apply at all times: so before every
         check that reads P/T (SBA 704.5f/g, combat damage 510.1a) the game is refreshed
* 510.1a a creature with power 0 or less assigns no combat damage (power.toNat)
`base` (printed P/T per object) and `effs` (object id, effect) are data supplied by cards.
-/
namespace CR.Gm

def ptOf (base : Nat → Int × Int) (effs : List (Nat × CEff (Int × Int))) (i : Nat) : Int × Int :=
  chars (base i) ((effs.filter (·.1 == i)).map (·.2))

def refresh (base : Nat → Int × Int) (effs : List (Nat × CEff (Int × Int))) (g : Game) : Game :=
  { g with objs := g.objs.map fun o =>
      if o.zone == .battlefield then
        let pt := ptOf base effs o.p.id
        { o with p := { o.p with power := pt.1.toNat, tough := pt.2 } }
      else o }

/-! ## Theorems (all states, all effects) -/

/-- refreshing twice = once: P/T come from base + effects, never from stale values. -/
theorem refresh_idem (base effs) (g : Game) : refresh base effs (refresh base effs g) = refresh base effs g := by
  unfold refresh; simp only [List.map_map]; congr 1; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split <;> simp_all

/-- refreshing never moves, creates or removes objects. -/
theorem refresh_keeps_ids (base effs) (g : Game) :
    (refresh base effs g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold refresh; simp only [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split <;> rfl

/-- 613.1: with no effects on it, a permanent has its printed toughness. -/
theorem no_effects_base (base) (effs : List (Nat × CEff (Int × Int))) (i : Nat) (h : ∀ e ∈ effs, e.1 ≠ i) :
    ptOf base effs i = base i := by
  unfold ptOf
  have : effs.filter (·.1 == i) = [] := List.filter_eq_nil_iff.mpr (fun e he => by simpa using h e he)
  rw [this]; exact chars_nil _

/-- 704.5f after refresh: SBA reads the LAYERED toughness of every battlefield permanent. -/
theorem sba_reads_layers (base effs) (g : Game) (o : GO) (ho : o ∈ (refresh base effs g).objs)
    (hb : o.zone = .battlefield) : o.p.tough = (ptOf base effs o.p.id).2 := by
  unfold refresh at ho; simp only [List.mem_map] at ho
  obtain ⟨x, _, hx⟩ := ho
  split at hx
  · subst hx; rfl
  · subst hx; simp_all

end CR.Gm

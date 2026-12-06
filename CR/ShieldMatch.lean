import CR.Shields
/-!
# 615.1a/615.6-style applicability: which shields see a damage event
A shield names what it watches: a recipient (or any), a source (or any: "damage that would be
dealt by [source]"), combat-only or all damage. Only applicable shields enter the 616.1 ordering;
the rest are untouched. Event = (source, recipient, combat?, amount).
-/
namespace CR.ShieldMatch
open CR.Prev

structure W where
  rcp : Option Nat
  src : Option Nat
  combatOnly : Bool
  sh : Sh

structure Ev where
  src : Nat
  rcp : Nat
  combat : Bool
  n : Nat

def sees (e : Ev) (w : W) : Bool :=
  (w.rcp.all (· == e.rcp)) && (w.src.all (· == e.src)) && (!w.combatOnly || e.combat)

/-- apply: run applicable shields (in the given order), leave the others as they are -/
def step (u : Bool) (e : Ev) (ws : List W) : Nat × List W :=
  let r := CR.Shields.run u e.n ((ws.filter (sees e)).map (·.sh))
  (r.1, ws.filter (fun w => !sees e w) ++ ((ws.filter (sees e)).zip r.2.2).map (fun p => { p.1 with sh := p.2 }))

/-- shields that do not see the event are kept exactly -/
theorem others_kept (u e ws) (w : W) (hw : w ∈ ws) (hn : sees e w = false) : w ∈ (step u e ws).2 := by
  simp [step, List.mem_append, List.mem_filter, hw, hn]

/-- no applicable shield: full damage -/
theorem none_sees (u e ws) (h : ∀ w ∈ ws, sees e w = false) : (step u e ws).1 = e.n := by
  have : ws.filter (sees e) = [] := List.filter_eq_nil_iff.mpr (fun w hw => by simp [h w hw])
  simp [step, this, CR.Shields.run]

/-- a combat-only shield never touches noncombat damage -/
theorem combat_only (e : Ev) (w : W) (hc : e.combat = false) (hw : w.combatOnly = true) : sees e w = false := by
  simp [sees, hc, hw]

/-- a source-specific shield ignores other sources -/
theorem other_source (e : Ev) (w : W) (s : Nat) (hs : w.src = some s) (hne : s ≠ e.src) : sees e w = false := by
  simp [sees, hs]; intro _ h; exact absurd h hne
end CR.ShieldMatch

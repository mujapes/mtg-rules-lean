import CR.DmgLoop
/-!
# 614.4 / 615.4 / 614.17a: effects can't go back in time (R24)

The loop's game history is `Game.evs`. Every instruction of a resolving spell or ability, after
the replacement loop (`primRD`), only APPENDS to it: what already happened is never rewritten.
So a replacement, prevention or "can't" effect that is created later can change only later
instructions (the set `rs` is read when the instruction is applied, 616.1), never an event that
already happened (614.4, 615.4, 614.17a).
* prim_prefix, primD_prefix, primRD_prefix: the old history is a prefix of the new one
* runRD_prefix: the same for a whole list of instructions (608.2c in order)
* past_fixed: two different replacement sets agree on everything that happened before
-/
namespace CR.NoBackInTime
open CR CR.Gm

theorem prim_prefix (src : Nat) (g : Game) (q : Prim) : g.evs <+: (prim src g q).evs := by
  cases q <;> simp only [prim] <;> (try split) <;> (try split) <;>
    first
    | exact List.prefix_refl _
    | exact List.prefix_append _ _
    | (simp only [setLife]; exact List.prefix_append _ _)
    | (simp only [onObj]; exact List.prefix_refl _)

theorem prim_prefix' (src : Nat) (g : Game) (q : Prim) (l : List Event) (h : g.evs = l) : l <+: (prim src g q).evs := h ▸ prim_prefix src g q

theorem toxG_evs (sp : SB.Perm) (pl : Nat) (cmb : Bool) (g : Game) : (toxG sp pl cmb g).evs = g.evs := by
  unfold toxG; split <;> rfl

theorem gainFromDamage_prefix (src : Nat) (g : Game) (pl n : Nat) :
    g.evs <+: (gainFromDamage src g pl n).evs := by
  by_cases h : ReplGame.costProhibited g (.prim src (.life pl n)) = true
  · rw [gainFromDamage_prohibited src g pl n h]
    exact List.prefix_refl _
  · simpa only [gainFromDamage, h, Bool.false_eq_true, ite_false] using prim_prefix src g (.life pl n)

theorem gainFromDamage_prefix' (src : Nat) (g : Game) (pl n : Nat) (l : List Event)
    (h : g.evs = l) : l <+: (gainFromDamage src g pl n).evs := h ▸ gainFromDamage_prefix src g pl n

theorem damagePlayer_prefix (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) :
    g.evs <+: (damagePlayer src g pl n cmb).evs := by
  by_cases h : damageLifeLossBlocked src g pl n = true
  · rw [damagePlayer_blocked_events _ _ _ _ _ h]
    exact List.prefix_append _ _
  · simpa only [damagePlayer, h, Bool.false_eq_true, ite_false] using prim_prefix src g (.dmgPl pl n cmb)

theorem primD_prefix (sp : SB.Perm) (src : Nat) (g : Game) (q : Prim) : g.evs <+: (primD sp src g q).evs := by
  cases q with
  | dmg t n =>
    simp only [primD]; split
    · exact List.prefix_refl _
    · have h1 : g.evs <+: (if shieldedAt g t then g.evs else g.evs ++ [.dmgObj src t n]) := by
        split
        · exact List.prefix_refl _
        · exact List.prefix_append _ _
      split
      · exact h1.trans (gainFromDamage_prefix' _ _ _ _ _ rfl)
      · exact h1
  | dmgPl pl n cmb =>
    simp only [primD]; split
    · exact List.prefix_refl _
    · have h1 : g.evs <+: (if sp.has Flag.infect then
          { g with pls := cdmPls g src pl n cmb (g.pls.modify pl (fun q => { q with poison := q.poison + n })), evs := g.evs ++ [.dmgPl src pl n cmb] }
          else damagePlayer src g pl n cmb).evs := by
        split
        · exact List.prefix_append _ _
        · exact damagePlayer_prefix _ _ _ _ _
      have h2 := h1.trans (by rw [toxG_evs]; exact List.prefix_refl _ :
        (if sp.has Flag.infect then
          { g with pls := cdmPls g src pl n cmb (g.pls.modify pl (fun q => { q with poison := q.poison + n })), evs := g.evs ++ [.dmgPl src pl n cmb] }
          else damagePlayer src g pl n cmb).evs <+: (toxG sp pl cmb (if sp.has Flag.infect then
          { g with pls := cdmPls g src pl n cmb (g.pls.modify pl (fun q => { q with poison := q.poison + n })), evs := g.evs ++ [.dmgPl src pl n cmb] }
          else damagePlayer src g pl n cmb)).evs)
      split
      · exact h2.trans (gainFromDamage_prefix' _ _ _ _ _ rfl)
      · exact h2
  | plus t n => exact prim_prefix src g _
  | minus t n => exact prim_prefix src g _
  | life pl d => exact prim_prefix src g _
  | poison pl n => exact prim_prefix src g _
  | ctr t k n => exact prim_prefix src g _
  | unctr t k n => exact prim_prefix src g _
  | heal t n => exact prim_prefix src g _
  | loy t n => exact prim_prefix src g _

theorem wbG_evs' (tr : List (Nat × Nat × Nat)) (g : Game) : (wbG tr g).evs = g.evs := by
  unfold wbG; split <;> rfl

/-- 614.4/615.4: after the replacement loop, the instruction only adds to the history -/
theorem primRD_prefix (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) :
    g.evs <+: (primRD sp pick rs src g q).evs := by
  unfold primRD; split
  · exact List.prefix_refl _
  · split
    · rw [wbG_evs']; exact List.prefix_refl _
    · exact List.IsPrefix.trans (by rw [wbG_evs']; exact List.prefix_refl _) (primD_prefix sp src _ _)

/-- 608.2c: a list of instructions, in order -/
def runRD (sp : SB.Perm) (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (src : Nat) (g : Game) (ps : List Prim) : Game :=
  ps.foldl (primRD sp pick rs src) g

theorem runRD_prefix (sp pick) (rs : List (Rep Prim)) (src : Nat) :
    ∀ (ps : List Prim) (g : Game), g.evs <+: (runRD sp pick rs src g ps).evs
  | [], _ => List.prefix_refl _
  | q :: qs, g => (primRD_prefix sp pick rs src g q).trans (runRD_prefix sp pick rs src qs _)

/-- 614.4/614.17a: whichever replacement or "can't" effects exist now, the events that already
happened are the same: both results extend the same past -/
theorem past_fixed (sp pick) (rs rs' : List (Rep Prim)) (src : Nat) (g : Game) (ps ps' : List Prim) :
    g.evs <+: (runRD sp pick rs src g ps).evs ∧ g.evs <+: (runRD sp pick rs' src g ps').evs :=
  ⟨runRD_prefix sp pick rs src ps g, runRD_prefix sp pick rs' src ps' g⟩

end CR.NoBackInTime

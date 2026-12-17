import CR.HookKeepP4
set_option linter.deprecated false
/-!
# R62 (GAPS 340): what a resolving pass does to a spell on top

resolveTopPrepared / gpassPrepared with the spell-leaving effect effF: the game after the pass is exactly
`window (wsys abil)` (117.5: SBAs + triggers) applied to `leaveStack s' x.1 z`, where
s' = sxoRun (effCC tbl x {s with stack := rest}) (608.2: the spell's own effect, then
replacement/sxo follow-ups). The exit uses the resolving profile, replacement
effects and any completion action before the priority window. The spell moves
on the game after its own effect.
General: all tables, all destinations, all states.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (608.2 + 608.3 + 117.5): resolving a spell on top = its effect, leave the stack to
its destination, then the window -/
theorem resolveTop_spell (abil) (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone)
    (n a : Nat) (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hs : s.stack = x :: rest) (hx : isSpell x = true) :
    resolveTopPrepared abil (effF tbl dest) n a s =
      window (wsys abil) n a (resolveSpellExit s.g (sxoRun (effCC tbl x { s with stack := rest })) x.1 (dest x.1)) := by
  unfold resolveTopPrepared; rw [hs]; simp only [effF, hx, if_true]

/-- the game component of leaving the stack, when no row of the game applies to the move (614.1 bridge) -/
theorem leaveStack_g (s : WG) (t : Nat) (z : Zone)
    (hr : ∀ r ∈ ReplGame.rows s.g, r.applies (.move t .stack (exZ s.g t z) {}) = false)
    (intrinsic : ReplGame.attractionInactive s.g (.move t .stack (exZ s.g t z) {}) = true) :
    (leaveStack s t z).g = moveStackObj s.g t (exZ s.g t z) := by
  rw [leaveStack_norow s t z hr intrinsic]; rfl

/-- a permanent spell entering with no ext-11 row and no applicable row of the game: moveStackObj -/
theorem leave_perm_g (s : WG) (t : Nat) (h11 : (s.g.ext 11).any (· == [Int.ofNat t]) = false)
    (hr : ∀ r ∈ ReplGame.rows s.g, r.applies (.move t .stack .battlefield {}) = false) :
    (leaveStack s t .battlefield).g = moveStackObj s.g t .battlefield := by
  have destination := exZ_plain s.g t .battlefield h11
  rw [leaveStack_g s t _ (by rw [destination]; exact hr) (by
    rw [destination]
    exact ReplGame.attractionInactive_destination _ _ _ _ _ (.inl rfl)), destination]

/-- permanent spell (dest = battlefield): the leave, then the window -/
theorem resolveTop_perm (abil tbl dest n a s x rest) (hs : s.stack = x :: rest) (hx : isSpell x = true)
    (hd : dest x.1 = .battlefield) (hprep : s.g.ext entersPreparedTag = []) :
    resolveTopPrepared abil (effF tbl dest) n a s =
      window (wsys abil) n a (leaveStack (sxoRun (effCC tbl x { s with stack := rest })) x.1 .battlefield) := by
  have hz : spellResolutionZone s.g x.1 (dest x.1) = .battlefield := by
    rw [hd, spellResolutionZone_battlefield]
  rw [resolveTop_spell abil tbl dest n a s x rest hs hx,
    resolveSpellExit_other _ _ _ _ (.inl (hd ▸ (by decide : Zone.battlefield ≠ .graveyard))) (.inr hprep), hz]

/-- THEOREM (117.4 lift): the pass completing the round on a permanent spell on top -/
theorem gpass_perm (t : CR.Table) (abil tbl dest) (p : PS) (x rest)
    (hn : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack = x :: rest) (hx : isSpell x = true)
    (hd : dest x.1 = .battlefield) (hprep : p.s.g.ext entersPreparedTag = [])
    (h11 : ((sxoRun (effCC tbl x { p.s with stack := rest })).g.ext 11).any (· == [Int.ofNat x.1]) = false) :
    (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s =
      window (wsys abil) t.n p.active
        (logResolution x (leaveStack (sxoRun (effCC tbl x { p.s with stack := rest })) x.1 .battlefield)) := by
  unfold gpassPrepared; rw [if_neg hn, hs]
  simp [resolveTopPrepared, hs, effF, hx, hd,
    resolveSpellExit_other _ _ _ .battlefield (.inl (by decide)) (.inr hprep), spellResolutionZone_battlefield]

end CR.HookResolve

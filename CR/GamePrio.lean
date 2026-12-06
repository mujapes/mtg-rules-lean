import CR.GameWin
/-!
# Resolution on the combined game (608, 117.3b, 117.5, 405)

* 608.1/405.5 the top object of the stack resolves; it leaves the stack
* 608.2 its effect is applied (here an ability = data: `eff : (Nat × Nat) → WG → WG`,
        the card-independent checks of 608.2b live in Resolve.lean)
* 117.3b/117.5 after resolution the active player receives priority — first the window:
        SBAs to fixpoint, then waiting triggers to the stack (GameWin)
Effects may themselves leave triggers waiting (their events): `eff` may add to `pend`.
Theorems hold for every state, every effect.
-/
namespace CR.Gm

/-- one resolution: pop, apply, then the 117.5 window before anyone gets priority. -/
def resolveTop (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (n active : Nat) (s : WG) : WG :=
  match s.stack with
  | [] => s
  | x :: rest => window (wsys abil) n active (eff x { s with stack := rest })

/-- after any resolution the game is ready for priority (117.5). -/
theorem resolve_ready (abil) (eff) (n active : Nat) (s : WG) (hs : s.stack ≠ []) :
    applies (resolveTop abil eff n active s).g = false ∧ (resolveTop abil eff n active s).pend = [] := by
  unfold resolveTop; split
  · contradiction
  · exact game_window_ready abil n active _

/-- 405.5: the rest of the stack stays underneath, untouched, as long as the effect
itself does not touch the stack (abilities that counter/move stack objects are the
exception and change `stack` explicitly). -/
theorem resolve_keeps_rest (abil) (eff : (Nat × Nat) → WG → WG) (n active : Nat) (s : WG)
    (x : Nat × Nat) (rest : List (Nat × Nat)) (hs : s.stack = x :: rest)
    (hstack : ∀ y t, (eff y t).stack = t.stack) :
    ∃ top, (resolveTop abil eff n active s).stack = top ++ rest := by
  unfold resolveTop; rw [hs]; simp only
  unfold window
  have hfix : ∀ t : WG, (sbaFix (wsys abil).toSBASys t).stack = t.stack := by
    intro t
    induction t using (measure fun t : WG => μ t.g).wf.induction with
    | _ t ih =>
      rw [sbaFix]; split
      · rename_i h
        rw [ih _ ((wsys abil).dec t h)]
        show (wstepL abil t).stack = t.stack
        unfold wstepL wstep; split
        · rfl
        · rfl
      · rfl
  rw [show ∀ t st, ((wsys abil).withStack t st).stack = st from fun _ _ => rfl]
  rw [show (wsys abil).pend = (fun t => chosen t.g t.pend) from rfl, show (wsys abil).stackOf = (·.stack) from rfl]
  obtain ⟨top, h⟩ := putAll_keeps n active (chosen (sbaFix (wsys abil).toSBASys (eff x { s with stack := rest })).g (sbaFix (wsys abil).toSBASys (eff x { s with stack := rest })).pend)
    (sbaFix (wsys abil).toSBASys (eff x { s with stack := rest })).stack
  refine ⟨top, ?_⟩
  rw [h, hfix, hstack]

/-- empty stack: nothing resolves (the step/phase ends instead, 500.2). -/
theorem resolve_empty (abil) (eff) (n active : Nat) (s : WG) (hs : s.stack = []) :
    resolveTop abil eff n active s = s := by
  unfold resolveTop; rw [hs]

end CR.Gm

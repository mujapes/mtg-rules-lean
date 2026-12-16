import CR.GameWin
/-!
# Resolution on the combined game (608, 117.3b, 117.5, 405)

* 608.1/405.5 the top object of the stack resolves; it leaves the stack
* 608.2 its effect is applied (here an ability = data: `eff : (Nat × Nat) → WG → WG`,
        the card-independent checks of 608.2b live in Resolve.lean)
* 117.3b/117.5 after resolution the active player receives priority — first the window:
        SBAs to fixpoint, then waiting triggers to the stack (GameWin)
The standalone entry point collects events produced by the effect. The
prepared entry point also supports callers that collect events themselves.
-/
namespace CR.GameValidAll
open CR.Gm

/-- 603.7b: a delayed trigger's copies for these events: one per matching event if it has a
duration, else once if any event matches -/
def dfire (d : DT) (evs : List Event) : List (Waiting (Nat × Nat)) :=
  if d.lasting then (evs.filter d.pat).map (fun _ => ⟨d.ctrl, (d.src, 2 * d.k + 2)⟩)
  else if evs.any d.pat then [⟨d.ctrl, (d.src, 2 * d.k + 2)⟩] else []

/-- 603.7b: a one-shot delayed trigger is gone once it triggered -/
def dleft (d : DT) (evs : List Event) : Bool := d.lasting || !evs.any d.pat

/-- 603.7c: the references of the delayed triggers that fired, keyed by the stack key they fire as -/
def drefsOf (ds : List DT) (f : DT → List Event) : List ((Nat × Nat) × Nat × Zone) :=
  ds.flatMap (fun d => match d.ref with
    | some r => if (dfire d (f d)).isEmpty then [] else [((d.src, 2 * d.k + 2), r)]
    | none => [])

/-- 603.7a: number new delayed triggers k, k+1, ... -/
def numb (k : Nat) : List DT → List DT
  | [] => []
  | d :: ds => { d with uid := k } :: numb (k + 1) ds

/-- the events a delayed trigger may see: new since `from`, and not before it existed (603.7a) -/
def devs (g : Game) (frm : Nat) (d : DT) : List Event := g.evs.drop (max d.born frm)

/-- 603.2h (R26): the controller took the action of ability ab this turn (ledger tag = this turn's cleanup count) -/
def tdoneG (g : Game) (c : Nat) (ab : Nat × Nat) : Bool := g.tdone.any (fun e => e.1 == g.cleanups && e.2.1 == c && e.2.2 == ab)

/-- 603.2d/603.2h (R31, GAPS 332): a batch of triggered instances as it is put into the waiting list:
once-each-turn ones whose action was taken this turn removed, then the extra-trigger effects in force
add their copies (TrigMulti) -/
def multT (fx : Game → List (Waiting (Nat × Nat) → Nat)) (once : (Nat × Nat) → Bool) (g : Game)
    (l : List (Waiting (Nat × Nat))) : List (Waiting (Nat × Nat)) :=
  TrigMulti.more (fx g) (TrigMulti.onceT once (tdoneG g) l)

end CR.GameValidAll

namespace CR.Gm
open CR.GameValidAll

/-- Resolve an effect whose trigger collection is supplied by its caller.
The input loop collects its own event batch, so this function must not
collect that batch a second time. -/
def resolveTopPrepared (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (n active : Nat) (s : WG) : WG :=
  match s.stack with
  | [] => s
  | x :: rest => window (wsys abil) n active (eff x { s with stack := rest })

/-- after any resolution the game is ready for priority (117.5). -/
theorem resolve_prepared_ready (abil) (eff) (n active : Nat) (s : WG) (hs : s.stack ≠ []) :
    applies (resolveTopPrepared abil eff n active s).g = false ∧ (resolveTopPrepared abil eff n active s).pend = [] := by
  unfold resolveTopPrepared; split
  · contradiction
  · exact game_window_ready abil n active _

/-- 405.5: the rest of the stack stays underneath, untouched, as long as the effect
itself does not touch the stack (abilities that counter/move stack objects are the
exception and change `stack` explicitly). -/
theorem resolve_prepared_keeps_rest (abil) (eff : (Nat × Nat) → WG → WG) (n active : Nat) (s : WG)
    (x : Nat × Nat) (rest : List (Nat × Nat)) (hs : s.stack = x :: rest)
    (hstack : ∀ y t, (eff y t).stack = t.stack) :
    ∃ top, (resolveTopPrepared abil eff n active s).stack = top ++ rest := by
  unfold resolveTopPrepared; rw [hs]; simp only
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
  rw [show (wsys abil).stackOf = (·.stack) from rfl]
  obtain ⟨top, h⟩ := putWaiting_keeps ((wsys abil).orderKey _ n active) ((wsys abil).pend (sbaFix (wsys abil).toSBASys (eff x { s with stack := rest })))
    (sbaFix (wsys abil).toSBASys (eff x { s with stack := rest })).stack
  refine ⟨top, ?_⟩
  rw [h, hfix, hstack]

/-- empty stack: nothing resolves (the step/phase ends instead, 500.2). -/
theorem resolve_prepared_empty (abil) (eff) (n active : Nat) (s : WG) (hs : s.stack = []) :
    resolveTopPrepared abil eff n active s = s := by
  unfold resolveTopPrepared; rw [hs]

/-- Collect ordinary and delayed triggers for a standalone resolution before
checking state-based actions. A caller that collects the same events itself
must use `resolveTopPrepared` instead. -/
def resolutionTriggers (abil : GO → List GPat) (before after : WG) : WG :=
  let start := before.g.evs.length
  let recent := after.g.evs.drop start
  let created := numb after.dfresh after.g.dnew
  let observations := after.dels.filter (DT.alive before.g) ++ created.filter (DT.alive after.g)
  let observed := devs after.g start
  let ordinary := wnew after after.g (collect abil before.g after.g recent)
  let delayed := multT after.wmore after.wonce after.g
    (observations.flatMap (fun trigger => dfire trigger (observed trigger)))
  { after with
    g := { after.g with dnew := [], drefs := after.g.drefs ++ drefsOf observations observed }
    dels := (after.dels ++ created).filter (fun trigger =>
      dleft trigger (observed trigger) && DT.alive after.g trigger)
    dfresh := after.dfresh + after.g.dnew.length
    pend := after.pend ++ sbaWaiting after after.g (ordinary ++ delayed) }

def observeResolution (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG)
    (key : Nat × Nat) (before : WG) : WG :=
  syncSiegePending (resolutionTriggers abil before (eff key before))

def resolveTop (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG)
    (n active : Nat) (s : WG) : WG :=
  resolveTopPrepared abil (observeResolution abil eff) n active s

theorem resolve_ready (abil) (eff) (n active : Nat) (s : WG) (hs : s.stack ≠ []) :
    applies (resolveTop abil eff n active s).g = false ∧ (resolveTop abil eff n active s).pend = [] :=
  resolve_prepared_ready abil _ n active s hs

theorem resolve_keeps_rest (abil) (eff : (Nat × Nat) → WG → WG) (n active : Nat) (s : WG)
    (x : Nat × Nat) (rest : List (Nat × Nat)) (hs : s.stack = x :: rest)
    (hstack : ∀ y t, (eff y t).stack = t.stack) :
    ∃ top, (resolveTop abil eff n active s).stack = top ++ rest :=
  resolve_prepared_keeps_rest abil _ n active s x rest hs hstack

theorem resolve_empty (abil) (eff) (n active : Nat) (s : WG) (hs : s.stack = []) :
    resolveTop abil eff n active s = s :=
  resolve_prepared_empty abil _ n active s hs

end CR.Gm

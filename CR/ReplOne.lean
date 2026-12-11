import CR.DmgLoop
/-!
# Core item 2, step 1 (round 4): ONE event type for replacement, ONE `repl` step (614-616)

`REv` is the one replacement-event type: effect primitives (damage 120 / 615, counters 614.16, life, poison),
draws (614.11), zone moves incl. entering (614.12/13), token creation (614.16), skipped steps (614.10).
`repl` = Replace.replace on it: 616.1 lowest tier first (616.1a-e), the affected player's pick, each effect at
most once per event (614.5), none = the event does not happen (614.17 can't-happen, 615 full prevention).
A replacement effect written for one kind (`Rep Prim` today: X.reps, the combat path) is a row of the one list
through `liftP`; BRIDGE `replace_liftP`: the one step on the lifted list does exactly what the old per-kind step
did. NOT YET: the rows live on RCtx / card data per path, not on Game; moves, draws, tokens and skips do not yet
call `repl` (see core-audit round 4).
-/
namespace CR.ReplOne
open CR CR.Gm

/-- the one replacement-event type -/
inductive REv where
  | prim (q : Prim)
  | draw (pl : Nat)
  | move (i : Nat) (to : Zone)
  | create (pl n : Nat)
  | skip (pl step : Nat)

/-- THE ONE replacement step -/
def repl (pick : List (Rep REv) → REv → Nat) (rs : List (Rep REv)) (e : REv) : Option REv × List (Rep REv) :=
  replace pick rs e

/-- a replacement effect on effect primitives as a row of the one list (it applies to no other kind) -/
def liftP (r : Rep Prim) : Rep REv where
  tag := r.tag
  tier := r.tier
  applies := fun e => match e with | .prim q => r.applies q | _ => false
  rewrite := fun e => match e with | .prim q => (r.rewrite q).map .prim | e => some e

theorem cands_liftP (rs : List (Rep Prim)) (q : Prim) :
    cands (rs.map liftP) (.prim q) = (cands rs q).map liftP := by
  unfold cands
  have hf : (rs.map liftP).filter (·.applies (.prim q)) = (rs.filter (·.applies q)).map liftP := by
    rw [List.filter_map]; rfl
  simp only [hf, List.map_map]
  have ht : ((fun r : Rep REv => r.tier) ∘ liftP) = (fun r : Rep Prim => r.tier) := rfl
  rw [ht, List.head?_map]
  simp only [Option.map_map, ht, List.filter_map]; rfl

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) : (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl

/-- BRIDGE (614.5 + 616.1 on the one list): with the chooser reading the same candidates, the one step on the lifted
rows yields the lifted result of the old per-kind step, fuel by fuel -/
theorem replaceF_liftP (pick : List (Rep Prim) → Prim → Nat) (pick' : List (Rep REv) → REv → Nat)
    (hp : ∀ cs q, pick' (cs.map liftP) (.prim q) = pick cs q) :
    ∀ (n : Nat) (rs : List (Rep Prim)) (q : Prim),
      (replaceF pick' n (rs.map liftP) (.prim q)).1 = (replaceF pick n rs q).1.map .prim := by
  intro n
  induction n with
  | zero => intro rs q; rfl
  | succ n ih =>
    intro rs q
    simp only [replaceF]
    rw [cands_liftP]
    cases hc : cands rs q with
    | nil => rfl
    | cons c cs =>
      simp only [List.map_cons]
      rw [show (liftP c :: cs.map liftP) = (c :: cs).map liftP from rfl, hp]
      have hg : ((c :: cs).map liftP).getD (pick (c :: cs) q) (liftP c) = liftP ((c :: cs).getD (pick (c :: cs) q) c) := by
        exact getD_map' liftP (c :: cs) _ c
      rw [hg]
      have hr : (rs.map liftP).filter (·.tag != (liftP ((c :: cs).getD (pick (c :: cs) q) c)).tag) =
          (rs.filter (·.tag != ((c :: cs).getD (pick (c :: cs) q) c).tag)).map liftP := by
        rw [List.filter_map]; rfl
      rw [hr]
      simp only [liftP]
      cases (((c :: cs).getD (pick (c :: cs) q) c).rewrite q) with
      | none => rfl
      | some q' => exact ih _ q'

/-- THEOREM (bridge): the loop's combat-damage replacement (DmgLoop.primRD over X.reps) is the one step `repl` on
the lifted rows -/
theorem replace_liftP (pick : List (Rep Prim) → Prim → Nat) (pick' : List (Rep REv) → REv → Nat)
    (hp : ∀ cs q, pick' (cs.map liftP) (.prim q) = pick cs q) (rs : List (Rep Prim)) (q : Prim) :
    (repl pick' (rs.map liftP) (.prim q)).1 = (replace pick rs q).1.map .prim := by
  unfold repl replace; rw [List.length_map]; exact replaceF_liftP pick pick' hp _ rs q

/-- THEOREM (614.5 on the one step): the rows left after an event are a sublist of the rows offered: each row is
used at most once on an event -/
theorem repl_once (pick : List (Rep REv) → REv → Nat) (rs : List (Rep REv)) (e : REv) :
    (repl pick rs e).2.Sublist rs := replaceF_sublist pick _ rs e

/-- THEOREM (614.1 on the one step): with no applicable row the event happens unchanged -/
theorem repl_none (pick : List (Rep REv) → REv → Nat) (rs : List (Rep REv)) (e : REv)
    (h : ∀ r ∈ rs, r.applies e = false) : (repl pick rs e).1 = some e :=
  replace_none_apply pick rs e h

end CR.ReplOne

import CR.GameTrig
/-!
# 117.5 window on the combined game: SBAs to fixpoint, then triggers to the stack (APNAP)

`WG` = game + waiting triggered abilities + the stack. Each SBA round adds the abilities
that its own zone events triggered (GameTrig.collect, look-back per 603.10a).
Instantiates Window.WinSys, so `window_ready` holds for the real game: after the window
no SBA applies and no triggered ability is left waiting — for all states and all cards.
-/
namespace CR.Gm
open CR.SB

/-- 613 inside the window: recompute power and toughness of every object by a rule `pt` that
reads the game (layers, static abilities, CDAs); nothing else changes -/
def upd (pt : Game → GO → Nat × Int) (g : Game) (o : GO) : GO :=
  { o with p := { o.p with power := (pt g o).1, tough := (pt g o).2 } }

def setPT (pt : Game → GO → Nat × Int) (g : Game) : Game := { g with objs := g.objs.map (upd pt g) }

/-- no layers: P/T as stored -/
def ptNone : Game → GO → Nat × Int := fun _ o => (o.p.power, o.p.tough)

theorem upd_none (g : Game) (o : GO) : upd ptNone g o = o := by
  cases o with | mk z t c ow p dz => cases p; rfl

theorem setPT_none (g : Game) : setPT ptNone g = g := by
  cases g with | mk objs => simp only [setPT]; congr 1; exact (List.map_congr_left (fun o _ => upd_none _ o)).trans (List.map_id objs)

theorem μ_setPT (pt) (g : Game) : μ (setPT pt g) = μ g := by
  unfold μ M setPT; simp only [List.map_map]; rfl

theorem mem_setPT (pt) (g : Game) (o : GO) (h : o ∈ (setPT pt g).objs) : ∃ x ∈ g.objs, o = upd pt g x := by
  simp only [setPT, List.mem_map] at h; obtain ⟨x, hx, e⟩ := h; exact ⟨x, hx, e.symm⟩

theorem upd_mem (pt) (g : Game) (x : GO) (h : x ∈ g.objs) : upd pt g x ∈ (setPT pt g).objs :=
  List.mem_map_of_mem h

/-- 208.3/301.7a: the default P/T rule: creatures keep their stored P/T, other objects (a Vehicle
that isn't crewed, any noncreature) have none (0/0) -/
def ptCre : Game → GO → Nat × Int := fun _ o =>
  if o.p.creatureOrBattle && !o.p.siege then (o.p.power, o.p.tough) else (0, 0)

theorem ptCre_idem (g : Game) : setPT ptCre (setPT ptCre g) = setPT ptCre g := by
  simp only [setPT, List.map_map]; congr 1
  apply List.map_congr_left; intro o _
  simp only [Function.comp, upd, ptCre]
  split <;> simp_all

/-- the window state carries the game's P/T rule (fixed for the game; default: no layers).
`ptIdem`: recomputing twice = once (613: characteristics come from base + effects) -/
structure WG where
  g     : Game
  pend  : List (Waiting (Nat × Nat)) := []
  stack : List (Nat × Nat) := []
  pt    : Game → GO → Nat × Int := ptCre
  ptIdem : ∀ g, setPT pt (setPT pt g) = setPT pt g := by exact ptCre_idem

/-- one SBA round, collecting what it triggered (603.2/603.3). -/
def wstep (abil : GO → List GPat) (s : WG) : WG :=
  if applies s.g then
    let g' := step s.g
    let new := (run (bfView s.g) s.g.fresh s.g.objs).2.1
    { s with g := g', pend := s.pend ++ collect abil s.g g' new }
  else s

/-- one SBA round on the recomputed board (613 before 704.3), collecting what it triggered;
idle when nothing applies -/
def wstepL (abil : GO → List GPat) (s : WG) : WG :=
  if applies (setPT s.pt s.g) then wstep abil { s with g := setPT s.pt s.g } else s

/-- 603.3b: the controllers' chosen order of the waiting abilities (stable, so APNAP grouping
afterwards keeps each player's choice) -/
def chosen (g : Game) (ws : List (Waiting (Nat × Nat))) : List (Waiting (Nat × Nat)) :=
  ws.mergeSort fun a b => decide (g.tord a.ab ≤ g.tord b.ab)

theorem chosen_eq_nil (g : Game) (ws : List (Waiting (Nat × Nat))) (h : chosen g ws = []) : ws = [] := by
  have := congrArg List.length h
  simpa [chosen, List.length_mergeSort] using this

/-- 603.3b: nothing lost or invented by the players' ordering -/
theorem chosen_perm (g : Game) (ws : List (Waiting (Nat × Nat))) : (chosen g ws).Perm ws :=
  List.mergeSort_perm _ _

/-- 603.3b: the waiting abilities go to the APNAP step in the order their controllers chose -/
theorem chosen_sorted (g : Game) (ws : List (Waiting (Nat × Nat))) :
    (chosen g ws).Pairwise fun a b => g.tord a.ab ≤ g.tord b.ab := by
  have h := List.pairwise_mergeSort (le := fun (a b : Waiting (Nat × Nat)) => decide (g.tord a.ab ≤ g.tord b.ab))
    (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) ws
  exact h.imp (fun hab => by simpa using hab)

/-- with no choice made (all ranks equal) the order they triggered in is kept -/
theorem chosen_default (g : Game) (ws : List (Waiting (Nat × Nat))) (h : ∀ k, g.tord k = 0) :
    chosen g ws = ws := by
  unfold chosen
  apply List.mergeSort_of_pairwise
  induction ws with
  | nil => exact List.Pairwise.nil
  | cons w t ih => exact List.Pairwise.cons (fun _ _ => by simp [h]) ih

def wsys (abil : GO → List GPat) : WinSys WG (Nat × Nat) where
  sba := wstepL abil
  applies := fun s => applies (setPT s.pt s.g)
  μ := fun s => μ s.g
  dec := fun s h => by
    show μ (wstepL abil s).g < μ s.g
    unfold wstepL; rw [if_pos h]; unfold wstep; simp only; rw [if_pos h, ← μ_setPT s.pt s.g]; exact dec _ h
  idle := fun s h => by unfold wstepL; rw [if_neg (by simp [h])]
  pend := fun s => chosen s.g s.pend
  stackOf := (·.stack)
  -- the window ends on the recomputed board (so the stored P/T are the layered ones)
  withStack := fun s st => { s with g := setPT s.pt s.g, stack := st, pend := [] }
  pend_clear := fun _ _ => by simp [chosen]
  putIdle := fun s _ h => by show applies (setPT s.pt (setPT s.pt s.g)) = false; rw [s.ptIdem]; exact h

/-- a property kept by recomputation and by a plain SBA round is kept by a layered round -/
theorem wstepL_pres (abil : GO → List GPat) (P : WG → Prop) (hr : ∀ s, P s → P { s with g := setPT s.pt s.g })
    (hw : ∀ s, P s → P (wstep abil s)) (s : WG) (h : P s) : P (wstepL abil s) := by
  unfold wstepL; split
  · exact hw _ (hr s h)
  · exact h

/-- 117.5 for the real game: after the window, nothing to do before priority. -/
theorem game_window_ready (abil : GO → List GPat) (n active : Nat) (s : WG) :
    applies (window (wsys abil) n active s).g = false ∧ (window (wsys abil) n active s).pend = [] :=
  ⟨sbaFix_done (wsys abil).toSBASys s, chosen_eq_nil _ _ (window_ready (wsys abil) n active s).2⟩

/-- triggers collected by an SBA round are kept until the window puts them on the stack. -/
theorem wstep_keeps (abil : GO → List GPat) (s : WG) (x : Waiting (Nat × Nat)) (h : x ∈ s.pend) :
    x ∈ (wstep abil s).pend := by
  unfold wstep; split
  · exact List.mem_append_left _ h
  · exact h

/-- an SBA death's own trigger is collected into the waiting list by that round. -/
theorem death_trigger_waits (abil : GO → List GPat) (s : WG) (o : GO) (k : Nat) (p : GPat)
    (ho : o ∈ s.g.objs) (hb : onBf o = true) (hd : dies (bfView s.g) o.p = true)
    (hk : (abil o)[k]? = some p)
    (hp : ∀ n, p o (.zone o.p.id n .battlefield .graveyard) = true)
    (hdz : deathZ o.dz = .graveyard) :
    ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ ∈ (wstep abil s).pend := by
  obtain ⟨n, hn, hc⟩ := sba_death_triggers abil s.g o k p ho hb hd hk hp hdz
  have happ : applies s.g = true := by
    unfold applies SB.applies; simp only [Bool.or_eq_true]
    refine Or.inl (Or.inl (Or.inr (List.any_eq_true.mpr ⟨o.p, ?_, hd⟩)))
    simp only [bfView, List.mem_map, List.mem_filter]; exact ⟨o, ⟨ho, hb⟩, rfl⟩
  unfold wstep; rw [if_pos happ]; simp only
  refine List.mem_append_right _ ?_
  simp only [collect, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
  exact List.mem_flatMap.mpr ⟨_, hn, hc⟩

end CR.Gm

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

structure WG where
  g     : Game
  pend  : List (Waiting (Nat × Nat)) := []
  stack : List (Nat × Nat) := []

/-- one SBA round, collecting what it triggered (603.2/603.3). -/
def wstep (abil : Nat → List GPat) (s : WG) : WG :=
  if applies s.g then
    let g' := step s.g
    let new := (run (bfView s.g) s.g.fresh s.g.objs).2.1
    { s with g := g', pend := s.pend ++ collect abil s.g g' new }
  else s

def wsys (abil : Nat → List GPat) : WinSys WG (Nat × Nat) where
  sba := wstep abil
  applies := fun s => applies s.g
  μ := fun s => μ s.g
  dec := fun s h => by
    show μ (wstep abil s).g < μ s.g
    unfold wstep; rw [if_pos h]; exact dec s.g h
  idle := fun s h => by unfold wstep; rw [if_neg (by simp [h])]
  pend := (·.pend)
  stackOf := (·.stack)
  withStack := fun s st => { s with stack := st, pend := [] }
  pend_clear := fun _ _ => rfl
  putIdle := fun _ _ h => h

/-- 117.5 for the real game: after the window, nothing to do before priority. -/
theorem game_window_ready (abil : Nat → List GPat) (n active : Nat) (s : WG) :
    applies (window (wsys abil) n active s).g = false ∧ (window (wsys abil) n active s).pend = [] :=
  window_ready (wsys abil) n active s

/-- triggers collected by an SBA round are kept until the window puts them on the stack. -/
theorem wstep_keeps (abil : Nat → List GPat) (s : WG) (x : Waiting (Nat × Nat)) (h : x ∈ s.pend) :
    x ∈ (wstep abil s).pend := by
  unfold wstep; split
  · exact List.mem_append_left _ h
  · exact h

/-- an SBA death's own trigger is collected into the waiting list by that round. -/
theorem death_trigger_waits (abil : Nat → List GPat) (s : WG) (o : GO) (k : Nat) (p : GPat)
    (ho : o ∈ s.g.objs) (hb : onBf o = true) (hd : dies (bfView s.g) o.p = true)
    (hk : (abil o.p.name)[k]? = some p)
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

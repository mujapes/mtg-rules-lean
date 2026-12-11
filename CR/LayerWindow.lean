import CR.SeatOK
import CR.GameStatic
set_option linter.deprecated false
/-!
# Layers inside the 117.5 window keep every whole-game invariant

Step 1 of putting layers (613) into the main game loop. `setPT pt` recomputes power and
toughness of every object (any rule `pt` that reads the game: `refresh`, `refreshS` with
static abilities and CDAs, ...) and changes nothing else. The layered window `wsysR (setPT pt)`
(SBAs read the recomputed P/T every round, GameStatic) keeps each invariant the plain window
keeps: valid ids, stack entries backed by cards (Valid₄), no token on the stack (Valid₅), no
spell among waiting triggers, tokens only on the battlefield, no orphan stack cards (Valid₆),
owners and controllers are seats.
-/
namespace CR.LayerWindow
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.SeatOK

/-- recompute power/toughness by any rule; nothing else changes -/
def upd (pt : Game → GO → Nat × Int) (g : Game) (o : GO) : GO :=
  { o with p := { o.p with power := (pt g o).1, tough := (pt g o).2 } }

def setPT (pt : Game → GO → Nat × Int) (g : Game) : Game := { g with objs := g.objs.map (upd pt g) }

theorem μ_setPT (pt) (g : Game) : μ (setPT pt g) = μ g := by
  unfold μ M setPT; simp only [List.map_map]; rfl

theorem mem_setPT (pt) (g : Game) (o : GO) (h : o ∈ (setPT pt g).objs) : ∃ x ∈ g.objs, o = upd pt g x := by
  simp only [setPT, List.mem_map] at h; obtain ⟨x, hx, e⟩ := h; exact ⟨x, hx, e.symm⟩

theorem upd_mem (pt) (g : Game) (x : GO) (h : x ∈ g.objs) : upd pt g x ∈ (setPT pt g).objs :=
  List.mem_map_of_mem h

/-- the layered window -/
def wsysL (pt : Game → GO → Nat × Int) (abil : GO → List GPat) := wsysR (setPT pt) (μ_setPT pt) abil

/-! ## recomputation keeps every invariant -/

theorem setPT_valid (pt) (g : Game) (h : Valid12 g) : Valid12 (setPT pt g) :=
  transfer g _ (by simp only [setPT, List.map_map]; rfl) rfl h

theorem setPT_ok (pt) (s : WG) (h : WinOK s) : WinOK { s with g := setPT pt s.g } := by
  refine ⟨?_, ?_, h.2.2⟩
  · intro x hx hs
    obtain ⟨o, ho, hi, hz⟩ := h.1 x hx hs
    exact ⟨upd pt s.g o, upd_mem pt s.g o ho, hi, hz⟩
  · intro o ho
    obtain ⟨x, hx, rfl⟩ := mem_setPT pt s.g o ho
    exact h.2.1 x hx

theorem setPT_v6 (pt) (s : WG) (h : Valid₆ s) : Valid₆ { s with g := setPT pt s.g } := by
  intro o ho hz
  obtain ⟨x, hx, rfl⟩ := mem_setPT pt s.g o ho
  exact h x hx hz

theorem setPT_seats {n : Nat} (pt) (g : Game) (h : Seats n g) : Seats n (setPT pt g) := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := mem_setPT pt g o ho
  exact h x hx

/-! ## one layered SBA round -/

theorem wstepR_pres (pt) (abil) (P : WG → Prop) (hr : ∀ s, P s → P { s with g := setPT pt s.g })
    (hw : ∀ s, P s → P (wstep abil s)) (s : WG) (h : P s) : P (wstepR (setPT pt) abil s) := by
  unfold wstepR; split
  · exact hw _ (hr s h)
  · exact h

/-! ## the layered window -/

theorem windowL_valid (pt abil) (n active : Nat) (s : WG) (h : Valid12 s.g) :
    Valid12 (window (wsysL pt abil) n active s).g := by
  unfold window
  exact sbaFix_pres (wsysL pt abil).toSBASys (fun s => Valid12 s.g)
    (fun s hs => wstepR_pres pt abil (fun s => Valid12 s.g) (fun s h => setPT_valid pt s.g h)
      (fun s h => wstep_valid abil s h) s hs) s h

theorem windowL_ok (pt abil) (n active : Nat) (s : WG) (h : WinOK s) :
    Valid₄ (window (wsysL pt abil) n active s) ∧ Valid₅ (window (wsysL pt abil) n active s).g := by
  have hf := sbaFix_pres (wsysL pt abil).toSBASys WinOK
    (fun s hs => wstepR_pres pt abil WinOK (setPT_ok pt) (wstep_ok abil) s hs) s h
  unfold window
  refine ⟨?_, hf.2.1⟩
  intro x hx hs
  simp only [wsysL, wsysR, putAll] at hx
  rcases foldl_push_mem _ _ x hx with hx | ⟨w, hw, rfl⟩
  · exact hf.1 x hx hs
  · have := hf.2.2 w ((chosen_perm _ _).mem_iff.mp ((apnap_perm _ _ _).mem_iff.mp hw)); rw [this] at hs; cases hs

theorem windowL_pend (pt abil) (n active : Nat) (s : WG) : (window (wsysL pt abil) n active s).pend = [] :=
  chosen_eq_nil _ _ (window_ready (wsysL pt abil) n active s).2

theorem windowL_tokens (pt abil) (n active : Nat) (s : WG) : TokensOnBf (window (wsysL pt abil) n active s).g := by
  unfold window
  show TokensOnBf (sbaFix (wsysL pt abil).toSBASys s).g
  intro o ho ht
  have hd := sbaFix_done (wsysL pt abil).toSBASys s
  simp only [wsysL, wsysR, applies, Bool.or_eq_false_iff] at hd
  have := List.any_eq_false.mp hd.1.2 (upd pt _ o) (upd_mem pt _ o ho)
  simp [ceases, upd, ht] at this; by_cases hb : o.zone = .battlefield; exact .inl hb; exact .inr (this.1 hb)

theorem windowL_v6 (pt abil) (n active : Nat) (s : WG) (h : Valid₆ s) : Valid₆ (window (wsysL pt abil) n active s) := by
  have hf := sbaFix_pres (wsysL pt abil).toSBASys Valid₆
    (fun s hs => wstepR_pres pt abil Valid₆ (setPT_v6 pt) (wstep_v6 abil) s hs) s h
  refine v6_of_back (sbaFix (wsysL pt abil).toSBASys s) _ (fun o ho hz => ⟨o, ho, rfl, hz⟩) ?_ hf
  intro x hx _
  show x ∈ putAll n active _ _
  exact foldl_push_keep _ _ x hx

theorem windowL_seats {n : Nat} (pt abil) (k active : Nat) (s : WG) (h : Seats n s.g) :
    Seats n (window (wsysL pt abil) k active s).g := by
  unfold window
  exact sbaFix_pres (wsysL pt abil).toSBASys (fun s => Seats n s.g)
    (fun s hs => wstepR_pres pt abil (fun s => Seats n s.g) (fun s h => setPT_seats pt s.g h)
      (fun s h => wstep_seats abil s h) s hs) s h

/-- THEOREM: the layered 117.5 window keeps every invariant the main loop relies on, and leaves
no SBA applicable to the recomputed board and no trigger waiting -/
theorem windowL_all {n : Nat} (pt abil) (k active : Nat) (s : WG)
    (h12 : Valid12 s.g) (hw : WinOK s) (h6 : Valid₆ s) (hs : Seats n s.g) :
    let w := window (wsysL pt abil) k active s
    Valid12 w.g ∧ WinOK w ∧ TokensOnBf w.g ∧ Valid₆ w ∧ Seats n w.g ∧
      applies (setPT pt w.g) = false ∧ w.pend = [] := by
  intro w
  have h45 := windowL_ok pt abil k active s hw
  have hp := windowL_pend pt abil k active s
  refine ⟨windowL_valid pt abil k active s h12, ⟨h45.1, h45.2, by intro v hv; rw [hp] at hv; cases hv⟩,
    windowL_tokens pt abil k active s, windowL_v6 pt abil k active s h6,
    windowL_seats pt abil k active s hs, (window_ready (wsysL pt abil) k active s).1, hp⟩


/-! ## Step 2 (done): the main loop's window `Gm.wsys` is now layered

`WG` carries the game's P/T rule `pt` (default `ptNone` = as stored) with `ptIdem`; every SBA
round of `Gm.wsys` checks the recomputed board, and the window stores it. -/
namespace Main
open CR.Gm

theorem wstepL_pt (abil) (s : WG) : (wstepL abil s).pt = s.pt := by
  unfold wstepL wstep; split
  · rfl
  · rfl

/-- the game's layer rule never changes in the window -/
theorem window_pt (abil) (n a : Nat) (s : WG) : (window (wsys abil) n a s).pt = s.pt := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => t.pt = s.pt)
    (fun t ht => (wstepL_pt abil t).trans ht) s rfl

/-- THEOREM (613 before 704.3/117.5): the window ends on a board whose P/T are exactly the
game's layered values -/
theorem window_layered (abil) (n a : Nat) (s : WG) :
    ∃ g1, (window (wsys abil) n a s).g = Gm.setPT s.pt g1 :=
  ⟨setTY (sbaFix (wsys abil).toSBASys s).tyOf (sbaFix (wsys abil).toSBASys s).ty (sbaFix (wsys abil).toSBASys s).g, by
    show Gm.setPT (sbaFix (wsys abil).toSBASys s).pt _ = _
    rw [sbaFix_pres (wsys abil).toSBASys (fun t => t.pt = s.pt) (fun t ht => (wstepL_pt abil t).trans ht) s rfl]⟩

end Main
end CR.LayerWindow

import CR.GameDuration
import CR.TsApnap
import CR.GameWin
/-!
# 611.3 / 613.7a static abilities generate continuous effects, stamped with their source

A static ability of a permanent on the battlefield (611.3a) produces continuous effects on
objects it names. Each effect's timestamp is its SOURCE's timestamp (613.7a), so attaching
an Equipment again (new ts, 701.3c) re-orders its effect among others in the same layer.
`sab name` = the static abilities of that card: given the game and the source object,
the (affected id, layer, function) triples.
-/
namespace CR.Gm
open CR

abbrev Sab := Game → GO → List (Nat × Layer × (Int × Int → Int × Int))

/-- an empty card table gives no ability instance -/
@[simp] theorem abNow_nil {β : Type} (g : Game) (s : SB.Perm) : abNow (fun _ => ([] : List β)) g s = [] := by
  unfold abNow abOfObject
  cases printed : (UNow.uNow g.tbase g (goOf g s) s.id).abP <;>
    split <;> simp [UNow.abOf, printed, List.flatMap_eq_nil_iff]

def staticEffs (sab : Nat → List Sab) (g : Game) : List (Nat × CEff (Int × Int)) :=
  (g.objs.filter onBf).flatMap fun src =>
    (abNow sab g src.p).zipIdx.flatMap fun si =>
      (si.1 g src).map fun e => (e.1, { layer := e.2.1, ts := src.p.ts, ap := TsApnap.rank g.pls.length g.apl src.p.ctrl, pos := si.2, f := e.2.2 })

/-- "equipped/enchanted creature gets +x/+y": the general attached-object static ability -/
def attachedGets (x y : Int) : Sab := fun _ src =>
  match src.p.attached with
  | some t => [(t, .ptMod, fun pt => (pt.1 + x, pt.2 + y))]
  | none => []

/-- 613.7a: every effect carries exactly the timestamp of a source on the battlefield -/
theorem static_ts (sab) (g : Game) (i : Nat) (e : CEff (Int × Int)) (h : (i, e) ∈ staticEffs sab g) :
    ∃ src ∈ g.objs, onBf src = true ∧ e.ts = src.p.ts := by
  simp only [staticEffs, List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨src, ⟨hs, hb⟩, s, _, t, _, ht⟩ := h
  cases ht; exact ⟨src, hs, hb, rfl⟩

/-- an unattached Equipment/Aura gives nothing -/
theorem attachedGets_none (x y : Int) (g : Game) (src : GO) (h : src.p.attached = none) : attachedGets x y g src = [] := by
  simp [attachedGets, h]

/-- 604.3: a characteristic-defining ability works in every zone. Off the battlefield only the
P/T-defining effects a card's static abilities produce for ITSELF apply (611.3a: other static
abilities function only on the battlefield) -/
def cdaZ (sab : Nat → List Sab) (g : Game) : List (Nat × CEff (Int × Int)) :=
  (g.objs.filter fun o => !onBf o).flatMap fun src =>
    (abNow sab g src.p).flatMap fun s =>
      ((s g src).filter fun e => e.1 == src.p.id && e.2.1 == .ptCDA).map fun e =>
        (e.1, { layer := e.2.1, ts := src.p.ts, ap := TsApnap.rank g.pls.length g.apl src.p.ctrl, f := e.2.2 })

/-- 611.3a + 613: P/T recomputed from base, static-ability effects (from the current game),
CDAs of cards in other zones (604.3) and the remaining resolved effects with durations -/
def refreshS (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (g : Game) : Game :=
  refresh base (staticEffs sab g ++ cdaZ sab g ++ live ds) g

/-- recomputing never creates, removes, renumbers or moves objects -/
theorem refreshS_ids (base sab ds) (g : Game) :
    (refreshS base sab ds g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [refreshS, refresh, List.map_map]; rfl

/-- no static abilities: the old recomputation exactly -/
theorem refreshS_nil (base ds) (g : Game) : refreshS base (fun _ => []) ds g = refresh base (live ds) g := by
  have : ∀ l : List GO, List.flatMap (fun (_ : GO) => ([] : List (Nat × CEff (Int × Int)))) l = [] := by
    intro l; induction l <;> simp_all
  have h0 : ∀ s : SB.Perm, abNow (fun _ => ([] : List Sab)) g s = [] := by
    intro s
    exact abNow_nil g s
  simp only [refreshS, staticEffs, cdaZ, h0, List.zipIdx_nil, List.flatMap_nil]; rw [this, this]; rfl

/-! ## 704.3 + 613: recompute P/T before every SBA check; the loop still terminates -/

theorem m_refresh (base effs) (o : GO) :
    m { o with p := { o.p with power := ((ptOf base effs o.p.id).1 + ((o.p.plus : Int) - o.p.minus)).toNat,
                               tough := (ptOf base effs o.p.id).2 + ((o.p.plus : Int) - o.p.minus) } } = m o := rfl

/-- recomputation keeps the SBA termination measure (it only changes power/toughness) -/
theorem μ_refresh (base effs) (g : Game) : μ (refresh base effs g) = μ g := by
  unfold μ M refresh; simp only [List.map_map]; rfl

/-- one SBA round on the freshly recomputed game -/
def wstepS (r : Game → Game) (abil : GO → List GPat) (s : WG) : WG := wstep abil { s with g := r s.g }

/-- with any recomputation that keeps μ, each real SBA round still strictly decreases μ
(704.3 loop terminates with layers in it) -/
theorem wstepS_dec (r : Game → Game) (hr : ∀ g, μ (r g) = μ g) (abil) (s : WG) (h : applies (r s.g) = true) :
    μ (wstepS r abil s).g < μ s.g := by
  unfold wstepS wstep; simp only; rw [if_pos h]; rw [← hr s.g]; exact dec _ h

theorem refreshS_μ (base sab ds) (g : Game) : μ (refreshS base sab ds g) = μ g := μ_refresh _ _ g

/-- one SBA round that first recomputes characteristics; idle when nothing applies -/
def wstepR (r : Game → Game) (abil : GO → List GPat) (s : WG) : WG :=
  if applies (r s.g) then wstep abil { s with g := r s.g } else s

/-- 117.5 machine with layers inside: SBAs read recomputed P/T every round -/
def wsysR (r : Game → Game) (hr : ∀ g, μ (r g) = μ g) (abil : GO → List GPat) : WinSys WG (Nat × Nat) where
  sba := wstepR r abil
  applies := fun s => applies (r s.g)
  μ := fun s => μ s.g
  dec := fun s h => by
    show μ (wstepR r abil s).g < μ s.g
    unfold wstepR; rw [if_pos h]; unfold wstep; simp only; rw [if_pos h, ← hr s.g]; exact dec _ h
  idle := fun s h => by unfold wstepR; rw [if_neg (by simp [h])]
  pend := fun s => chosen s.g s.pend
  stackOf := (·.stack)
  withStack := fun s st => { s with stack := st, pend := [] }
  pend_clear := fun _ _ => by simp [chosen]
  putIdle := fun _ _ h => h

/-- 117.5 for the real game WITH layers: after the window no SBA applies to the recomputed
game and no trigger waits — priority may be given. -/
theorem window_ready_layers (base sab ds) (abil : GO → List GPat) (n active : Nat) (s : WG) :
    applies (refreshS base sab ds (window (wsysR (refreshS base sab ds) (refreshS_μ base sab ds) abil) n active s).g) = false ∧
    (window (wsysR (refreshS base sab ds) (refreshS_μ base sab ds) abil) n active s).pend = [] :=
  ⟨(window_ready (wsysR (refreshS base sab ds) (refreshS_μ base sab ds) abil) n active s).1,
   chosen_eq_nil _ _ (window_ready (wsysR (refreshS base sab ds) (refreshS_μ base sab ds) abil) n active s).2⟩

end CR.Gm

import CR.SeatOK
import CR.GameStatic
/-!
# The window's P/T rule instantiated with real static abilities (611.3a, 613, 604.3)

`ptS base sab ds` = printed P/T (`base`, by card name lookup supplied by the card data), then
every continuous effect from static abilities on the battlefield, self-CDAs in other zones and
resolved effects with durations, in layer order, then counters (613.4c). It is exactly
`refreshS` (setPT_ptS). It is a legal `WG.pt`: recomputing twice = once (ptS_idem), PROVIDED
static abilities do not read power/toughness (`PTBlind`): 613.1 orders the layers so that
P/T (layer 7) is computed last, from what the earlier layers produced; an ability deciding
WHAT it affects from current P/T would make the result depend on stale P/T.
-/
namespace CR.PTStatic
open CR CR.Gm

/-- the P/T rule: layered P/T plus counters, read from the current game -/
def ptS (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) : Game → GO → Nat × Int :=
  fun g o =>
    let pt := ptOf base (staticEffs sab g ++ cdaZ sab g ++ live ds) o.p.id
    let ctr : Int := (o.p.plus : Int) - o.p.minus
    ((pt.1 + ctr).toNat, pt.2 + ctr)

/-- the window's recomputation with `ptS` is `refreshS` -/
theorem setPT_ptS (base sab ds) (g : Game) : Gm.setPT (ptS base sab ds) g = refreshS base sab ds g := rfl

/-- static abilities that never read power or toughness: changing only P/T of every object
(any rule) changes no effect they generate -/
def PTBlind (sab : Nat → List Sab) : Prop :=
  ∀ (pt : Game → GO → Nat × Int) (g : Game) (n : Nat) (s : Sab), s ∈ sab n →
    ∀ o ∈ g.objs, s (Gm.setPT pt g) (Gm.upd pt g o) = s g o

theorem fm_congr {α β} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons]; rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem upd_upd (pt) (g g' : Game) (o : GO) (h : pt g' (Gm.upd pt g o) = pt g o) :
    Gm.upd pt g' (Gm.upd pt g o) = Gm.upd pt g o := by
  generalize hx : Gm.upd pt g o = x at h
  subst hx; unfold Gm.upd at h; unfold Gm.upd; rw [h]

/-- any P/T rule that ignores stored P/T is idempotent. Shared by the `*_idem` theorems:
`congrArg` on the objects field instead of `congr 1`, which first tried (and failed, after
unfolding the whole rule) to close the goal by defeq. -/
theorem setPT_idem_of_dep (pt : Game → GO → Nat × Int)
    (hd : ∀ q (g : Game) (o : GO), pt (Gm.setPT q g) (Gm.upd q g o) = pt g o) (g : Game) :
    Gm.setPT pt (Gm.setPT pt g) = Gm.setPT pt g := by
  conv => lhs; unfold Gm.setPT
  simp only [List.map_map]
  unfold Gm.setPT
  refine congrArg (fun l => { g with objs := l }) ?_
  apply List.map_congr_left; intro o _
  exact upd_upd _ _ _ _ (hd _ g o)

theorem onBf_upd (pt) (g : Game) (o : GO) : onBf (Gm.upd pt g o) = onBf o := rfl

theorem blind_nil : PTBlind (fun _ => []) := by intro _ _ _ s hs; simp at hs

/-- "equipped/enchanted creature gets +x/+y" reads only `attached`: P/T-blind -/
theorem blind_attached (x y : Int) (pt) (g : Game) (o : GO) :
    attachedGets x y (Gm.setPT pt g) (Gm.upd pt g o) = attachedGets x y g o := rfl


end CR.PTStatic

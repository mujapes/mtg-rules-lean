import CR.PTStatic
/-!
# 613.4 staged P/T: static abilities may read power/toughness (closes the PTBlind hypothesis)

GAPS 249: `PTStatic.ptS` lets a static ability read the STORED P/T of the last recompute, so
"creatures with power 2 or less get +1/+0" could oscillate. The CR fixes the order: layer 7
has sublayers 7a CDA, 7b set, 7c modify (+ counters, 613.4c), 7d switch, and each sublayer is
applied to the result of the earlier ones. So here every sublayer's effects are generated on a
VIEW of the game whose P/T are the values after the earlier sublayers, starting from printed
P/T (`base`). Stored P/T are never read (the game is `erase`d first).

THEOREM ptL_idem: for EVERY family of static abilities (no hypothesis), recomputing twice =
recomputing once; `wgL` is a window state with this rule.
(Effects in layers 1-6 do not touch P/T and are ignored here.)
-/
namespace CR.PTLayered
open CR CR.Gm CR.PTStatic

/-- forget stored power/toughness -/
def eraseO (o : GO) : GO := { o with p := { o.p with power := 0, tough := 0 } }
def erase (g : Game) : Game := { g with objs := g.objs.map eraseO }

theorem eraseO_upd (q) (g : Game) (o : GO) : eraseO (Gm.upd q g o) = eraseO o := rfl

theorem erase_setPT (q) (g : Game) : erase (Gm.setPT q g) = erase g := by
  unfold erase Gm.setPT; simp only [List.map_map]; rfl

/-- the view a sublayer sees: P/T after the earlier sublayers -/
def withPT (E : Game) (r : GO → Int × Int) : Game :=
  { E with objs := E.objs.map fun o => { o with p := { o.p with power := (r o).1.toNat, tough := (r o).2 } } }

/-- the effects of one sublayer, generated on a view -/
def effsAt (sab : Nat → List Sab) (ds : List DEff) (L : Layer) (V : Game) : List (Nat × CEff (Int × Int)) :=
  (staticEffs sab V ++ cdaZ sab V ++ live ds).filter (·.2.layer == L)

/-- apply one sublayer (timestamp order inside it, 613.7) to the earlier result `r` -/
def stage (sab : Nat → List Sab) (ds : List DEff) (E : Game) (L : Layer) (r : GO → Int × Int) :
    GO → Int × Int := fun o =>
  chars (r o) (((effsAt sab ds L (withPT E r)).filter (·.1 == o.p.id)).map (·.2))

/-- 613.4c: plus-one and minus-one counters, in sublayer 7c -/
def ctrAdd (r : GO → Int × Int) : GO → Int × Int := fun o =>
  let c : Int := (o.p.plus : Int) - o.p.minus
  ((r o).1 + c, (r o).2 + c)

/-- 613.4a-d in order, from printed P/T -/
def rStaged (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (E : Game) : GO → Int × Int :=
  let r1 := stage sab ds E .ptCDA (fun o => base o.p.id)
  let r2 := stage sab ds E .ptSet r1
  let r3 := ctrAdd (stage sab ds E .ptMod r2)
  stage sab ds E .ptSwitch r3

/-- the window's P/T rule: reads the game only after erasing stored P/T -/
def ptL (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) : Game → GO → Nat × Int :=
  fun g o => let r := rStaged base sab ds (erase g) (eraseO o); (r.1.toNat, r.2)

/-- the rule never depends on stored P/T -/
theorem ptL_dep (base sab ds) (q) (g : Game) (o : GO) :
    ptL base sab ds (Gm.setPT q g) (Gm.upd q g o) = ptL base sab ds g o := by
  unfold ptL; rw [erase_setPT, eraseO_upd]

/-- THEOREM (613.4, no hypothesis on abilities): staged recomputation twice = once -/
theorem ptL_idem (base sab ds) (g : Game) :
    Gm.setPT (ptL base sab ds) (Gm.setPT (ptL base sab ds) g) = Gm.setPT (ptL base sab ds) g := by
  conv => lhs; unfold Gm.setPT
  simp only [List.map_map]
  unfold Gm.setPT; congr 1
  apply List.map_congr_left; intro o _
  exact upd_upd _ _ _ _ (ptL_dep base sab ds _ g o)

/-- the window state with the staged layered rule; any card pool qualifies -/
def wgL (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (g : Game) : WG :=
  { g := g, pt := ptL base sab ds, ptIdem := ptL_idem base sab ds }

/-- 613.4b before 7c: an ability in 7c sees P/T AFTER every set effect (its view is built from
the 7b result) -/
theorem mod_sees_set (base sab ds) (E : Game) :
    let r2 := stage sab ds E .ptSet (stage sab ds E .ptCDA (fun o => base o.p.id))
    rStaged base sab ds E = stage sab ds E .ptSwitch (ctrAdd (stage sab ds E .ptMod r2)) := rfl

end CR.PTLayered

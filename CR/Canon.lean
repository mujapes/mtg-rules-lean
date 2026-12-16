import CR.EndPhaseResolution
import CR.PTFixed
import CR.GameMain
import CR.UNowPT
/-!
# The canonical game instance (12-11, trust audit entry)

The loop `GameLeaveAll.lrun` reads P/T and types through the window state's fields `WG.pt` / `WG.ty`
(defaults: `ptCre` / `tyNone`, no layers). Before this module every layered rule had its own partial
instance (`wgStore`, `wgD`, `wgP`, `wgFD`, `wgDT`); none was THE game. `wgC` is: one definition wiring
the full layer readers into the loop:
- 613.1a-d / 613.4 layers 1-7 as ONE pass: every layer reader is a projection of UNowPT.uAll (layers 1-6 =
  UNow.uNow, then the layer-7 stages 7a-7d over the P/T row language, card data `ptab` = static P/T abilities
  as rows); the P/T reader is `UNowPT.ptA base ptab` (its P/T projection, stored P/T erased);
- 613.1d layer 4 (types): `tyGT` (the type projection of the ONE layer pass, UNow.uNow, over the printed-type
  table Game.tbase of the input game (card data, like the objects); every other layer reader of the loop is a projection of the same
  pass), subtype -> type map `tf`.
`crun` runs the canonical layer readers, the ordinary turn loop, and phase-ending resolution.
-/
namespace CR.Canon
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.GameMain CR.SeatOK

/-- THE canonical window state: every layer reader the loop consults is the full rule -/
def wgC (base : Nat → Int × Int) (ptab : Nat → List UNowPT.PAb) (tf : Nat → Option Nat)
    (s : WG) : WG :=
  { s with pt := UNowPT.ptA base ptab, ptIdem := UNowPT.ptA_idem base ptab, tyOf := tf, ty := tyGT,
           tyS := tyGT_stable tf (UNowPT.ptA base ptab) }

/-- 208.5: supply zero independently for each missing printed P/T
component before the ordinary continuous-effect layers run. -/
def printedBasePT (values : Nat → Option Int × Option Int) (id : Nat) : Int × Int :=
  let (power, toughness) := values id
  (power.getD 0, toughness.getD 0)

def wgPrintedPT (values : Nat → Option Int × Option Int) (ptab : Nat → List UNowPT.PAb)
    (tf : Nat → Option Nat) (s : WG) : WG :=
  wgC (printedBasePT values) ptab tf s

theorem printedBasePT_no_power (values : Nat → Option Int × Option Int) (g : Game) (o : GO)
    (found : g.objs.find? (·.p.id == o.p.id) = some o) (plain : l1Hit g o.p.id = false)
    (key : o.p.pk = none) (setPT : o.p.cpt = none) (missing : (values o.p.id).1 = none) :
    (ptB (printedBasePT values) g o.p.id).1 = 0 := by
  rw [ptB_plain _ g o found plain key setPT]
  simp [printedBasePT, missing]

theorem printedBasePT_no_toughness (values : Nat → Option Int × Option Int) (g : Game) (o : GO)
    (found : g.objs.find? (·.p.id == o.p.id) = some o) (plain : l1Hit g o.p.id = false)
    (key : o.p.pk = none) (setPT : o.p.cpt = none) (missing : (values o.p.id).2 = none) :
    (ptB (printedBasePT values) g o.p.id).2 = 0 := by
  rw [ptB_plain _ g o found plain key setPT]
  simp [printedBasePT, missing]

#guard
  let creature (id : Nat) : GO :=
    { zone := .battlefield
      p := { id := id, ctrl := 0, name := id, power := 9, tough := 9, damage := 0, dt := false,
             legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }
  let a := creature 1
  let b := creature 2
  let g : Game :=
    { objs := [a, b], pls := [], fresh := 3
      tbase := fun _ => ⟨2 ^ SB.CT.creature, true, []⟩ }
  let base := fun id => if id == 1 then (none, some 4) else (some 3, none)
  let state := wgPrintedPT base (fun _ => []) (fun _ => none) { g := g }
  state.pt g a == (0, 4) && state.pt g b == (3, 0)

/-- a loop state put on the canonical instance -/
def fcC (base : Nat → Int × Int) (ptab : Nat → List UNowPT.PAb) (tf : Nat → Option Nat) (s : FC) : FC :=
  { s with cc := { s.cc with c := { s.cc.c with ps := { s.cc.c.ps with s := wgC base ptab tf s.cc.c.ps.s } } } }

/-- THE GAME: the loop run on the canonical instance (audit entry) -/
def crun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn)
    (base : Nat → Int × Int) (ptab : Nat → List UNowPT.PAb) (tf : Nat → Option Nat) (s : FC) : FC :=
  EndPhaseResolution.run R ctr cpy dest tgt legal X a is (fcC base ptab tf s)

/-- well-formed (1): a fresh game stays fresh on the canonical instance (Fresh reads no layer field) -/
theorem fresh_C (n base ptab tf) (s : FC) (h : Fresh n s) : Fresh n (fcC base ptab tf s) :=
  ⟨h.ids, h.fresh, h.stack, h.pend, h.tokens, h.zones, h.outz, h.atk, h.blk, h.prio, h.sba, h.seats⟩

/-- THEOREM (well-formed (2)): the canonical game never reaches an invalid state, for any inputs -/
theorem crun_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (base ptab tf) (s : FC) (hs : Fresh R.table.n s) (is : List FIn) :
    GameOK R.table.n (crun R ctr cpy dest tgt legal X a is base ptab tf s) :=
  EndPhaseResolution.run_ok R ctr cpy dest tgt legal X a is _ hR hX (fresh_ok _ _ (fresh_C _ base ptab tf s hs))

/-- THEOREM (well-formed (3)): along the whole canonical game the P/T rule stays the full layer rule -/
theorem crun_pt (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) (is : List FIn) (base ptab tf) (s : FC) :
    (crun R ctr cpy dest tgt legal X a is base ptab tf s).cc.c.ps.s.pt = UNowPT.ptA base ptab :=
  EndPhaseResolution.run_pt R ctr cpy dest tgt legal X a is _

/-- THEOREM (208.3, 301.7a/b on the canonical game): along the whole game the P/T the loop gives an object is
(0, 0) while it is a permanent the one pass does not make a creature (a Vehicle not crewed), and the layer-7 result of the same
pass from its printed values once it is one -/
theorem crun_noncreature_no_pt (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) (is : List FIn) (base ptab tf)
    (s : FC) (g : Game) (o : GO) (hb : onBf o = true)
    (hc : ((UNowPT.uPT (objIds g) (UNowPT.pRows ptab (UNowPT.erase g)) (UNowPT.pBase base (UNowPT.erase g)
      (UNow.uNow g.tbase g o))) o.p.id).1.ty.cre = false) :
    (crun R ctr cpy dest tgt legal X a is base ptab tf s).cc.c.ps.s.pt g o = (0, 0) := by
  rw [crun_pt]; exact UNowPT.ptA_noncreature base ptab g o hb hc

theorem crun_creature_pt (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) (is : List FIn) (base ptab tf)
    (s : FC) (g : Game) (o : GO)
    (hasPT : UNowPT.stationOffBattlefield g o = false)
    (hc : ((UNowPT.uPT (objIds g) (UNowPT.pRows ptab (UNowPT.erase g)) (UNowPT.pBase base (UNowPT.erase g)
      (UNow.uNow g.tbase g o))) o.p.id).1.ty.cre = true) :
    (crun R ctr cpy dest tgt legal X a is base ptab tf s).cc.c.ps.s.pt g o =
      (((UNowPT.uPT (objIds g) (UNowPT.pRows ptab (UNowPT.erase g)) (UNowPT.pBase base (UNowPT.erase g)
        (UNow.uNow g.tbase g o))) o.p.id).2.pt.1.toNat,
       ((UNowPT.uPT (objIds g) (UNowPT.pRows ptab (UNowPT.erase g)) (UNowPT.pBase base (UNowPT.erase g)
        (UNow.uNow g.tbase g o))) o.p.id).2.pt.2) := by
  rw [crun_pt]; exact UNowPT.ptA_onePass base ptab g o hasPT hc

end CR.Canon

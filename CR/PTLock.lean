import CR.PTLayered
/-!
# 613.6 in the staged P/T rule: an ability's affected set is locked at its first sublayer

GAPS 250. `PTLayered.ptL` asked every static ability again in each P/T sublayer. 613.6: once
an effect starts applying in one layer, the parts in later layers apply to the SAME objects,
even if what decided them has changed in between. So here, for each source on the battlefield
and each of its static abilities, the effects of sublayer L come from the EARLIEST sublayer L0 (7a..L)
whose own view makes the ability produce an effect IN L0 (where it first applies).

THEOREM ptK_idem: still idempotent for every family of static abilities.
-/
namespace CR.PTLock
open CR CR.Gm CR.PTStatic CR.PTLayered

/-- the source as a given view shows it -/
def srcAt (r : GO → Int × Int) (o : GO) : GO :=
  { o with p := { o.p with power := (r o).1.toNat, tough := (r o).2 } }

/-- the first sublayer whose view makes the ability yield an effect in that very sublayer -/
def firstHit (E : Game) (s : Sab) (src : GO) : List (Layer × (GO → Int × Int)) → List (Nat × Layer × (Int × Int → Int × Int))
  | [] => []
  | (L, r) :: rs => let es := s (withPT E r) (srcAt r src); if es.any (·.2.1 == L) then es else firstHit E s src rs

/-- sublayer L's effects with 613.6 locking; `rs` = results before 7a, .., before L -/
def lockedEffs (sab : Nat → List Sab) (E : Game) (L : Layer) (rs : List (Layer × (GO → Int × Int))) :
    List (Nat × CEff (Int × Int)) :=
  ((E.objs.filter onBf).flatMap fun src =>
    (abNow sab E src.p).zipIdx.flatMap fun si =>
      (firstHit E si.1 src rs).map fun e => (e.1, ({ layer := e.2.1, ts := src.p.ts, ap := TsApnap.rank E.pls.length E.apl src.p.ctrl, pos := si.2, f := e.2.2 } : CEff (Int × Int))))
  |>.filter (·.2.layer == L)

def effsK (sab : Nat → List Sab) (ds : List DEff) (E : Game) (L : Layer) (rs : List (Layer × (GO → Int × Int)))
    (r : GO → Int × Int) : List (Nat × CEff (Int × Int)) :=
  lockedEffs sab E L rs ++ (cdaZ sab (withPT E r) ++ live ds).filter (·.2.layer == L)

/-- apply sublayer L to the current result `r`; `rs` ends with `r` -/
def stageK (sab : Nat → List Sab) (ds : List DEff) (E : Game) (L : Layer) (rs : List (Layer × (GO → Int × Int)))
    (r : GO → Int × Int) : GO → Int × Int := fun o =>
  chars (r o) (((effsK sab ds E L rs r).filter (·.1 == o.p.id)).map (·.2))

def rLock (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (E : Game) : GO → Int × Int :=
  let r0 : GO → Int × Int := fun o => base o.p.id
  let r1 := stageK sab ds E .ptCDA [(.ptCDA, r0)] r0
  let r2 := stageK sab ds E .ptSet [(.ptCDA, r0), (.ptSet, r1)] r1
  let r3 := ctrAdd (stageK sab ds E .ptMod [(.ptCDA, r0), (.ptSet, r1), (.ptMod, r2)] r2)
  stageK sab ds E .ptSwitch [(.ptCDA, r0), (.ptSet, r1), (.ptMod, r2), (.ptSwitch, r3)] r3

def ptK (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) : Game → GO → Nat × Int :=
  fun g o => let r := rLock base sab ds (erase g) (eraseO o); (r.1.toNat, r.2)

theorem ptK_dep (base sab ds) (q) (g : Game) (o : GO) :
    ptK base sab ds (Gm.setPT q g) (Gm.upd q g o) = ptK base sab ds g o := by
  unfold ptK; rw [erase_setPT, eraseO_upd]

/-- any P/T rule that ignores stored P/T is idempotent (generic: keeps `congr` cheap) -/
theorem idem_of_dep (pt : Game → GO → Nat × Int)
    (hd : ∀ q (g : Game) (o : GO), pt (Gm.setPT q g) (Gm.upd q g o) = pt g o) (g : Game) :
    Gm.setPT pt (Gm.setPT pt g) = Gm.setPT pt g := by
  conv => lhs; unfold Gm.setPT
  simp only [List.map_map]
  unfold Gm.setPT; congr 1
  apply List.map_congr_left; intro o _
  exact upd_upd _ _ _ _ (hd _ g o)

/-- THEOREM (613.4 + 613.6, no hypothesis on abilities): locked staged recomputation twice = once -/
theorem ptK_idem (base sab ds) (g : Game) :
    Gm.setPT (ptK base sab ds) (Gm.setPT (ptK base sab ds) g) = Gm.setPT (ptK base sab ds) g := by
  exact idem_of_dep _ (ptK_dep base sab ds) g

def wgK (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (g : Game) : WG :=
  { g := g, pt := ptK base sab ds, ptIdem := ptK_idem base sab ds }

/-- 613.6: an ability that produced effects at an earlier view keeps that output in later
sublayers, whatever later views would say -/
theorem locked_first (E : Game) (s : Sab) (src : GO) (r : GO → Int × Int) (rs : List (Layer × (GO → Int × Int)))
    (L : Layer) (h : (s (withPT E r) (srcAt r src)).any (·.2.1 == L) = true) :
    firstHit E s src ((L, r) :: rs) = s (withPT E r) (srcAt r src) := by
  simp [firstHit, h]

end CR.PTLock

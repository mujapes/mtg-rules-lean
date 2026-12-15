import CR.TransformFace
import CR.DayNightFace
/-!
# 702.145b/e "This permanent can't transform except due to its daybound/nightbound ability" (R37) — a LEAF

Daybound (702.145b) and nightbound (702.145e) each include a static ability: the permanent can't transform
except due to that ability. On the loop there are two kinds of transform:
* effects: TransformFace.transformF can face i (any spell or ability, through its `can` argument)
* the day/night rules themselves: GameValidAllP1.dnTf via dnEnter / dnFC (R37), driven by RCtx.dnFlipL
`dnGuard db nb can` is the `can` every other transform effect uses when daybound/nightbound card data
db/nb is in play (db o: front face has daybound, nb o: back face has nightbound, as CR/KwDaybound).
* locked: an effect never transforms a permanent with daybound or nightbound (nothing happens)
* others_as_before: for any other permanent the effect's own `can` decides as before
* day/night still transforms it: the day/night step does not go through `can` (DayNightFace.anytime_ts)
-/
namespace CR.DayboundLock
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.TransformLoop CR.TransformFace

/-- the object with id i, if any -/
def objOf (g : Game) (i : Nat) : Option GO := g.objs.find? (·.p.id == i)

/-- 702.145b/e: i has daybound or nightbound -/
def bound (db nb : GO → Bool) (g : Game) (i : Nat) : Bool :=
  match objOf g i with
  | some o => db o || nb o
  | none => false

/-- the transform permission of every effect other than the day/night rules -/
def dnGuard (db nb : GO → Bool) (can : Game → Nat → Bool) (g : Game) (i : Nat) : Bool :=
  can g i && !bound db nb g i

/-- THEOREM (702.145b/e): an effect does not transform a daybound or nightbound permanent: nothing happens -/
theorem locked (db nb can face) (g : Game) (i : Nat) (h : bound db nb g i = true) :
    (transformF (dnGuard db nb can) face i).run g = g :=
  tfF_cant _ face i g (by simp [dnGuard, h])

/-- A live daybound or nightbound keyword prevents the ordinary transform
instruction independently of the instruction's card-data permission. -/
theorem live_locked (can face) (g : Game) (id : Nat) (bound : dayNightTransformLocked g id = true) :
    (transformF can face id).run g = g := by
  simp [tfF_run, tfG, canTurnOver, bound]

/-- THEOREM: any other permanent: the effect's own permission decides, as before -/
theorem others_as_before (db nb can face) (g : Game) (i : Nat) (h : bound db nb g i = false) :
    (transformF (dnGuard db nb can) face i).run g = (transformF can face i).run g := by
  have e : dnGuard db nb can g i = can g i := by simp [dnGuard, h]
  rw [tfF_run, tfF_run]
  unfold tfG canTurnOver; rw [e]

/-- THEOREM (702.145c/f with b/e): the day/night step still transforms (and restamps) the permanents its own
card data lists, guard or not: it does not read any effect's permission -/
theorem dn_not_guarded (X : RCtx) (t : FC) (o : GO) (ho : o ∈ t.cc.c.ps.s.g.objs) (hb : onBf o = true)
    (hl : o.p.id ∈ X.dnFlipL (X.dnBecome t.cc.c.ps.s.g t.dn) t.cc.c.ps.s.g)
    (hu : faceTurnPermitted t.cc.c.ps.s.g o.p.id = true) :
    ∃ o' ∈ (GameLeaveAll.dnFC X t).cc.c.ps.s.g.objs, o'.p.id = o.p.id ∧ o'.zone = o.zone ∧ t.cc.c.ps.s.g.fresh ≤ o'.p.ts :=
  DayNightFace.anytime_ts X t o ho hb hl hu

end CR.DayboundLock

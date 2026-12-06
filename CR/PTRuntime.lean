import CR.TypedGame
/-!
# 613.4b P/T-setting effects created during play (GAPS 299)
`EffI.typeC ... (some (p, t))` ("becomes a 3/3 creature") also records a P/T-setting effect in
`Game.pteffs`. `ptG` reads the latest one for the object, else the default rule `ptCre`. It reads
no stored P/T of objects it sets, so recomputing twice = once, and it can be the game's P/T rule.
-/
namespace CR.PTRuntime
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

def lastSet (g : Game) (id : Nat) : Option (Int × Int) :=
  (g.pteffs.filter (fun e => e.1 = id)).getLast?.map (fun e => (e.2.1, e.2.2.1))

/-- 613.4b: the latest P/T-setting effect wins (timestamp order); none: the default rule -/
def ptG : Game → GO → Nat × Int := fun g o =>
  match lastSet g o.p.id with
  | some v => (v.1.toNat, v.2)
  | none => ptCre g o

theorem lastSet_setPT (pt) (g : Game) (id : Nat) : lastSet (setPT pt g) id = lastSet g id := rfl

theorem ptG_idem (g : Game) : setPT ptG (setPT ptG g) = setPT ptG g := by
  simp only [setPT, List.map_map]; congr 1
  apply List.map_congr_left; intro o _
  simp only [Function.comp, upd, ptG]
  have e : lastSet { g with objs := List.map (upd ptG g) g.objs } o.p.id = lastSet g o.p.id := rfl
  rw [e]; split
  · rfl
  · simp only [ptCre]; split <;> simp_all

/-- a game whose layers 4 and 7b both read effects created during play -/
def wgP (tf : Nat → Option Nat) (base : Nat → TyV) (s : WG) : WG :=
  { s with pt := ptG, ptIdem := ptG_idem, tyOf := tf, ty := tyG base, tyS := tyG_stable tf base ptG }

/-- THEOREM (613.4b): "becomes a p/t creature" gives the object that P/T -/
theorem becomes_pt (g : Game) (o : GO) (pre : List (Nat × Int × Int × Bool)) (p t : Int) (e : Bool) :
    ptG { g with pteffs := pre ++ [(o.p.id, p, t, e)] } o = (p.toNat, t) := by
  simp [ptG, lastSet, List.filter_append]

/-- THEOREM: whole games whose P/T rule is ptG (runtime 613.4b effects) never reach an invalid state -/
theorem pt_runtime_game_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (_hpt : s.cc.c.ps.s.pt = ptG) (is : List FIn) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is s) :=
  no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is

end CR.PTRuntime

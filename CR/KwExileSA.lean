import CR.KwPlotForetell
/-!
# 116.2 the plot / foretell special actions on the loop (R31, GAPS 340 (4))

R31 hub: `FIn.exileSA pl i k`: player pl, holding priority during their own turn, exiles hand card
i through its k-th exile-from-hand special action (card data `Rules.exSA`: cost paid now, cost to
cast it later, sorcery timing for that cast), paying the cost from their pool; no stack, they keep
priority (116.3). The card becomes a new object in exile (400.7, zone event) and its owner gets a
restricted lasting permission on it (Game.lcast/lcastT: a later turn, 702.170d/702.143a; sorcery
timing for plot), used by castC (CR/KwPlotForetell).
* 702.170a plot = action (cost, {0}, sorcery timing); 702.143a foretell = action ({2}, foretell cost,
  any timing) (`plotA`, `foretellA`)
* sa_step: the loop's step on the action
* sa_needs_priority / sa_not_own_turn: 116.2h/116.2k only the priority holder, only on their own turn
  (702.170a "your main phase", 702.143a "during their turn")
* sa_plot_timing: 116.2k/702.170a a plot action needs a main phase and an empty stack
* sa_no_card: nothing happens without such a card / action
* saG_perm / saG_restr: the owner's permission on the new exile object, castable on a later turn
* saG_no_stack: 116.2/116.3 the stack and the priority holder are untouched by the action itself
-/
namespace CR.KwExileSA
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.KwPlotForetell

/-- 702.170a: plot [cost]: cast it later without paying its mana cost, at sorcery timing -/
def plotA (cost : Cost) : Cost × Cost × Bool := (cost, zero, true)

/-- 702.143a: foretell: pay {2} now, cast it later for its foretell cost -/
def foretellA (fcost : Cost) : Cost × Cost × Bool := ({ colored := {}, generic := 2 }, fcost, false)

/-- the loop's result of the action (fcstep's exileSA branch) -/
def saRes (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt)
    (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) (pl i k : Nat) : FC :=
  match saFind R s.cc.c.ps.s.g pl i k with
  | some oa =>
    if seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl && saTime R s pl oa k && ReplGame.moveOK s.cc.c.ps.s.g i (saOrigin s.cc.c.ps.s.g i) .exile &&
        (payS s.cc.c pl oa.2.1).isSome then
      { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } }
    else s
  | none => s

theorem sa_step (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (hd : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = saRes R ctr cpy dest tgt legal X s pl i k := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]; rfl

/-- THEOREM (116.2): a player without priority can't take the action -/
theorem sa_needs_priority (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hp : seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl = false) : fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  rw [sa_step R ctr cpy dest tgt legal X a s pl i k hd]; unfold saRes
  have : (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl) = false := by simpa using hp
  split
  · simp [this]
  · rfl

/-- THEOREM (702.170a, 702.143a): only during the player's own turn -/
theorem sa_not_own_turn (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hp : seatAllowed s.cc.c.ps.s.g s.pos.active pl = false) (hk : ∀ oa, saFind R s.cc.c.ps.s.g pl i k = some oa → R.exSAk oa.1.p.name k ≠ 2) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  rw [sa_step R ctr cpy dest tgt legal X a s pl i k hd]; unfold saRes
  have : (seatAllowed s.cc.c.ps.s.g s.pos.active pl) = false := by simpa using hp
  split
  · rename_i oa hf
    have hk' := hk oa hf
    have ht : saTime R s pl oa k = false := by
      unfold saTime; split <;> simp_all
    simp [ht]
  · rfl

/-- THEOREM (702.170a): a sorcery-timed action (plot) needs a main phase and an empty stack -/
theorem sa_plot_timing (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (oa : GO × (Cost × Cost × Bool)) (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hs : oa.2.2.2 = true) (hk : R.exSAk oa.1.p.name k = 0)
    (hne : s.cc.c.ps.s.stack.isEmpty = false) : fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  rw [sa_step R ctr cpy dest tgt legal X a s pl i k hd]; unfold saRes; rw [hf]
  simp [saTime, hk, hs, hne]

/-- THEOREM: without such a hand card and action nothing happens -/
theorem sa_no_card (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hf : saFind R s.cc.c.ps.s.g pl i k = none) : fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  rw [sa_step R ctr cpy dest tgt legal X a s pl i k hd]; unfold saRes; rw [hf]

/-- THEOREM (702.170a/d, 702.143a): the owner's permission names the new exile object, with the
cost to cast it later -/
theorem saG_perm (g : Game) (i owner : Nat) (a : Cost × Cost × Bool) :
    (owner, g.fresh, a.2.1) ∈ (saG g i owner a).lcast := by
  simp [saG]

/-- THEOREM (702.170d, 702.143a): castable only on a later turn, at sorcery timing iff plot -/
theorem saG_restr (g : Game) (i owner : Nat) (a : Cost × Cost × Bool) :
    lastRestr (saG g i owner a) g.fresh = some (g.fresh, g.cleanups, true, a.2.2) := by
  simp [saG, lastRestr]

/-- THEOREM (116.2/116.3): the action uses no stack and does not pass priority -/
theorem saG_no_stack (c : CS) (i owner : Nat) (a : Cost × Cost × Bool) (pl : Nat) (k : Cost) :
    (setGame (saG c.ps.s.g i owner a) (saPaid c pl k)).ps.s.stack = c.ps.s.stack ∧
    (setGame (saG c.ps.s.g i owner a) (saPaid c pl k)).ps.holder = c.ps.holder := ⟨rfl, rfl⟩

end CR.KwExileSA

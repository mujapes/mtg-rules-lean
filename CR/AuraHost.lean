import CR.CardTypes
/-!
# 303.4 Auras in the loop: host choice (303.4f), general enchant conditions (303.4a), settled boards

* 303.4a/704.5m: SB.hostA = kind restriction (SB.hostOK) and a general condition SB.HostP on the
  CURRENT host; SB.dies checks it at every SBA round (CardTypes.aura_hostP_dies).
* 303.4f: EffI.putOntoC t: the Aura's controller chooses the host (Game.hostC, a loop input like
  Game.keep); an illegal choice is not allowed, so a legal one is used when one exists.
* 303.4g: no legal host: the Aura stays in its zone (CardTypes.aura_put_stays via putOnto).
-/
namespace CR.AuraHost
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 303.4f: a legal choice by the player is the host -/
theorem pickHost_choice (g : Game) (t : Nat) (h : hostOkFor g t (g.hostC t) = true) :
    pickHost g t = g.hostC t := by simp [pickHost, h]

/-- 303.4f: if any permanent is a legal host, the host used is legal -/
theorem pickHost_legal (g : Game) (t h : Nat) (hb : h ∈ (g.objs.filter onBf).map (·.p.id))
    (hh : hostOkFor g t h = true) : hostOkFor g t (pickHost g t) = true := by
  unfold pickHost
  split
  · assumption
  · split
    · rename_i x hx; exact List.find?_some hx
    · rename_i hn
      have := List.find?_eq_none.mp hn h hb
      rw [hh] at this; exact absurd rfl this

/-- THEOREM (303.4/704.5m in the loop): after every accepted input, every Aura on the battlefield
enchants a legal host: a permanent that exists, is not itself and satisfies its CURRENT kind and
general restriction (SB.hostA), or a player still in the game -/
theorem auras_legal_after_window (R ctr cpy dest tgt legal X ap m) (cc : CC) :
    let g := (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g
    ∀ o ∈ (bfView g).bf, o.aura = true → AuraOK (bfView g) o :=
  (fcAct_board R ctr cpy dest tgt legal X ap m cc).1

end CR.AuraHost

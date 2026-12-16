import CR.GameValidStackP7
/-!
# 306.6, 310.5: planeswalkers and battles can be attacked, on the loop's declaration (R34)

The loop's attack declaration (GameValidStackP7, 508.1b) keeps an attacker only if its target passes
`atkTgtOK`: a player, a planeswalker (Perm.pw) or a battle (Perm.hasType CT.battle) on the battlefield, whose
defending player (the planeswalker's controller, the battle's protector, 310.9d) is a live opponent at
the table.
* 306.6: a planeswalker an opponent controls is a legal attack target (pw_attackable); a permanent
  that is not a planeswalker can't be attacked as one (not_pw)
* 310.5: a battle an opponent protects is a legal attack target (battle_attackable); a battle the
  attacking player protects can't be attacked (own_battle, 310.9d with 508.1b)
-/
namespace CR.AttackTargets
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (306.6): a planeswalker controlled by a live opponent at the table can be attacked -/
theorem pw_attackable (g : Game) (prot : Nat → Option Nat) (n ap i : Nat) (p : SB.Perm)
    (hp : permOf g i = some p) (hw : p.pw = true) (hc : opposingTeam g ap p.ctrl = true) (hl : liveP g p.ctrl = true) (hn : p.ctrl < n) :
    atkTgtOK g prot n ap (.pw i) = true := by
  simp [atkTgtOK, defOf, hp, hw, hc, hl, hn]

/-- THEOREM (306.6, 508.1b): something that is not a planeswalker can't be attacked as a planeswalker -/
theorem not_pw (g : Game) (prot : Nat → Option Nat) (n ap i : Nat) (h : (permOf g i).any (·.pw) = false) :
    atkTgtOK g prot n ap (.pw i) = false := by
  simp [atkTgtOK, h]

/-- THEOREM (310.5, 310.9d): a battle protected by a live opponent at the table can be attacked -/
theorem battle_attackable (g : Game) (prot : Nat → Option Nat) (n ap i d : Nat) (p : SB.Perm)
    (hp : permOf g i = some p) (hs : p.siege = true) (hd : prot i = some d) (hok : protOK g i d = true) (hc : opposingTeam g ap d = true) (hn : d < n) :   -- W1c: hok, the protector can still be its protector (704.5y)
    atkTgtOK g prot n ap (.battle i) = true := by
  have hl : liveP g d = true := by
    have h := hok
    simp only [protOK_spec, Bool.and_eq_true] at h
    exact h.1
  simp [atkTgtOK, defOf, protNow, currentBattleProtector, hp, SB.Perm.hasType, SB.CT.creature, SB.CT.planeswalker, SB.CT.battle, hs, hd, hok, hc, hl, hn]

/-- 310.5 and 310.9a: the attack-target check also accepts a battle with no
battle subtype when its controller is the appropriate defending player. -/
theorem non_siege_attackable (g : Game) (prot : Nat → Option Nat) (n ap i : Nat) (p : SB.Perm)
    (hp : permOf g i = some p) (hb : p.battleNS = true) (hs : p.siege = false)
    (hd : prot i = some p.ctrl) (hl : liveP g p.ctrl = true) (hc : opposingTeam g ap p.ctrl = true) (hn : p.ctrl < n) :
    atkTgtOK g prot n ap (.battle i) = true := by
  have hprot : protOK g i p.ctrl = true := by simp [protOK_spec, hp, hs, hb, hl]
  simp [atkTgtOK, defOf, protNow, currentBattleProtector, hp, SB.Perm.hasType, SB.CT.creature, SB.CT.planeswalker, SB.CT.battle, hb, hd, hprot, hc, hl, hn]

/-- THEOREM (310.9d, 508.1b): a battle the attacking player protects can't be attacked by them -/
theorem own_battle (g : Game) (prot : Nat → Option Nat) (n ap i : Nat) (hd : protNow g prot i = some ap) :   -- W1c: the protector as of now (704.5x/y)
    atkTgtOK g prot n ap (.battle i) = false := by
  simp [atkTgtOK, defOf, hd]

/-- 508.1b and 805.10b: a target whose defending player is on the
attacking player's team is ineligible. -/
theorem teammate_target (g : Game) (prot : Nat → Option Nat) (n ap d : Nat) (t : ATgt)
    (hd : defOf g prot t = some d) (ht : teamOf g ap = teamOf g d) :
    atkTgtOK g prot n ap t = false := by
  simp [atkTgtOK, hd, opposingTeam, ht]

/-- 508.1b: a target represented by a player who has left the game is ineligible. -/
theorem departed_defender (g : Game) (prot : Nat → Option Nat) (n ap d : Nat) (t : ATgt)
    (hd : defOf g prot t = some d) (hl : liveP g d = false) :
    atkTgtOK g prot n ap t = false := by
  simp [atkTgtOK, hd, hl]

private def grantAttackExceptionGame (g : Game) (id : Nat) (permission : AttackException)
    (untilCleanup : Bool) : Game :=
  if (findBf g id).isSome then
    let through := if untilCleanup then (g.cleanups : Int) else -1
    Ext.put g attackExceptionTag [(id : Int), permission.code, through]
  else g

/-- 609.4: permit an exception for one permanent's attack declaration.
The permission does not grant haste or remove defender from the permanent. -/
def grantAttackException (id : Nat) (permission : AttackException) (untilCleanup : Bool := true) : EffI :=
  .book (fun g => grantAttackExceptionGame g id permission untilCleanup) (fun g => by
    dsimp only
    unfold grantAttackExceptionGame
    split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem grantAttackException_reads (g : Game) (id : Nat) (permission : AttackException)
    (untilCleanup : Bool) (present : (findBf g id).isSome = true) :
    attackAsThough ((grantAttackException id permission untilCleanup).run g) id permission = true := by
  cases untilCleanup <;>
    simp [grantAttackException, EffI.run, grantAttackExceptionGame, present,
      Ext.put, attackAsThough, lsLive, List.any_append]

theorem grantAttackException_keeps (g : Game) (id other : Nat) (permission previous : AttackException)
    (untilCleanup : Bool) (existing : attackAsThough g other previous = true) :
    attackAsThough ((grantAttackException id permission untilCleanup).run g) other previous = true := by
  by_cases present : (findBf g id).isSome = true
  · unfold attackAsThough at existing
    simp only [grantAttackException, EffI.run, grantAttackExceptionGame, present, ite_true, Ext.put,
      attackAsThough, List.any_append, lsLive] at *
    rw [existing]
    rfl
  · simpa [grantAttackException, EffI.run, grantAttackExceptionGame, present] using existing

/-- 609.4a: the two exceptions are tested together by attack eligibility. -/
theorem attackExceptions_together (g : Game) (o : GO)
    (timing : attackAsThough g o.p.id .withHaste = true)
    (defender : attackAsThough g o.p.id .withoutDefender = true) :
    attackTimingOK g o = true ∧ attackDefenderOK g o = true := by
  simp [attackTimingOK, attackDefenderOK, timing, defender]

#guard
  let p : SB.Perm :=
    { id := 1, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false, legend := false,
      creatureOrBattle := true, ctype := 2 ^ SB.CT.creature,
      kw := 2 ^ SB.Flag.sick ||| 2 ^ SB.Flag.defender }
  let creature : GO := { zone := .battlefield, p }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game := { objs := [creature], pls := [player, player], fresh := 2 }
  let first := (grantAttackException 1 .withHaste).run g
  let both := (grantAttackException 1 .withoutDefender).run first
  (eligible g 0, eligible first 0, eligible both 0,
    (kw6 both creature).testBit SB.Flag.defender, (kw6 both creature).testBit SB.Flag.haste) ==
    ([], [], [1], true, false)

end CR.AttackTargets

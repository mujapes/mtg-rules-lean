import CR.FightG
/-!
# R112: 701.14c on the machine's fight (a LEAF)

`Gm.fightG` is the loop's fight: each creature deals damage equal to its (pre-fight) power to the other.
-/
namespace CR.FightM
open CR CR.Gm

/-- THEOREM (701.14c): a creature that fights itself is dealt damage by itself twice, each time equal to
its power (as two damage events from its own last known characteristics); for a plain creature both are
the machine's plain damage primitive -/
theorem fight_self (ctlOf tox kind) (g : Game) (a : Nat) (pa : SB.Perm) (ha : permOf g a = some pa) :
    fightG ctlOf tox kind g a a =
      dealDmg pa (ctlOf a) (tox a) false kind (dealDmg pa (ctlOf a) (tox a) false kind g (.obj a) pa.power) (.obj a) pa.power := by
  simp [fightG, ha]

theorem fight_self_plain (ctlOf tox kind) (g : Game) (a : Nat) (pa : SB.Perm) (ha : permOf g a = some pa)
    (hk : kind a = ⟨true, false, false⟩) (hw : pa.has Flag.wither = false) (hi : pa.has Flag.infect = false)
    (hd : pa.has SB.Flag.deathtouch = false) (hl : pa.has Flag.lifelink = false) (hn : pa.power ≠ 0) :
    fightG ctlOf tox kind g a a = prim pa.id (prim pa.id g (.dmg a pa.power)) (.dmg a pa.power) := by
  rw [fight_self ctlOf tox kind g a pa ha, dealDmg_plain_creature pa _ _ _ kind g a _ hk hw hi hd hl hn,
    dealDmg_plain_creature pa _ _ _ kind _ a _ hk hw hi hd hl hn]

end CR.FightM

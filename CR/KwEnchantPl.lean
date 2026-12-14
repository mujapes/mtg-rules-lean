import CR.GameAttach
/-!
# 702.5d Auras that enchant a player (R32) — a LEAF over the loop's attach operations

702.5d: an Aura that can enchant a player (enchant kind 4) can be attached to players and can't be
attached to permanents; an Aura that enchants permanents can't be attached to a player.
* encPl_not_perm: attachLegal (the permanent-host check of every attach the loop makes) refuses it
* encPerm_not_pl: attachPG (the loop's attach-to-player) leaves the game unchanged for an Aura whose
  enchant kind is not "player"
* encPl_attaches: an enchant-player Aura on the battlefield is attached to a player in the game
-/
namespace CR.KwEnchantPl
open CR CR.Gm

theorem encPl_not_perm (a h : GO) (ha : a.p.aura = true) (hk : a.p.enchK = 4) : attachLegal a h = false := by
  simp [attachLegal, ha, hk]

theorem encPerm_not_pl (g : Game) (a q : Nat) (o : GO) (hf : findBf g a = some o) (hk : o.p.enchK ≠ 4) :
    attachPG g a q = g := by
  simp [attachPG, hf, hk]

theorem encPl_attaches (g : Game) (a q : Nat) (o : GO) (hf : findBf g a = some o) (ha : o.p.aura = true)
    (hk : o.p.enchK = 4) (hq : q < g.pls.length) (newTarget : o.p.attachedPl ≠ some q) : attachPG g a q = attachStamped g a (attachPF g q) := by
  simp [attachPG, hf, ha, hk, hq, newTarget]

end CR.KwEnchantPl

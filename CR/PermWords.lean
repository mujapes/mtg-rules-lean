import CR.CardWords
/-!
# 110.1 / 110.2 / 110.2a / 110.5b-d on the real Game

* 110.1  a permanent is an object on the battlefield (`isPerm`); it stops being one by leaving.
* 110.2 / 110.2a  a card put onto the battlefield from outside the game (400.11b, `bringOut`)
  enters under the control of the player who put it there and is owned by them (108.3).
* 110.5b  it enters untapped (status default).
* 110.5d  status belongs to permanents only: the `tapped` field of an object off the battlefield
  is not read by `permStatus`.
-/
namespace CR.PermWords
open CR.Gm CR.SB CR.GameValid CR.CardWords

/-- 110.1 -/
def isPerm (o : GO) : Bool := o.zone == .battlefield

/-- 110.5 / 110.5d: the tapped status, only for permanents -/
def permStatus (o : GO) : Option Bool := if isPerm o then some o.p.tapped else none

theorem status_only_perm (o : GO) (h : o.zone ≠ .battlefield) : permStatus o = none := by
  simp [permStatus, isPerm, h]

/-- 110.1: leaving the battlefield ends being a permanent -/
theorem leave_not_perm (o : GO) (z : Zone) (h : z ≠ .battlefield) : isPerm { o with zone := z } = false := by
  simp [isPerm, h]

/-- 110.2a + 108.3: brought onto the battlefield from outside: owner and controller are the player -/
theorem newOut_owner (c : GO) (pl n : Nat) : (newOut c pl .battlefield n).owner = pl := rfl

theorem newOut_ctrl (c : GO) (pl n : Nat) : (newOut c pl .battlefield n).p.ctrl = pl := by
  simp [newOut, Perm.printed]

/-- 110.5b: it enters untapped, and it is a permanent -/
theorem newOut_untapped (c : GO) (pl n : Nat) :
    permStatus (newOut c pl .battlefield n) = some false := by
  simp [permStatus, isPerm, newOut, Perm.printed]

/-- 110.1 + 108.2: what enters this way is a card permanent -/
theorem newOut_card_perm (c : GO) (pl n : Nat) :
    isPerm (newOut c pl .battlefield n) = true ∧ isCard (newOut c pl .battlefield n) = true := ⟨rfl, rfl⟩

end CR.PermWords

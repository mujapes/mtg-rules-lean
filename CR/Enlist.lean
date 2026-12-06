/-!
# 702.154 enlist: optional attack cost (508.1g): tap up to one untapped creature you control that
isn't attacking and has haste or has been under your control since the turn began; then +X/+0,
X = its power (read on resolution of the linked trigger). Can't enlist itself (154c).
-/
namespace CR.Enl

structure C where
  id : Nat
  untapped : Bool
  attacking : Bool
  canTap : Bool      -- haste or controlled since turn start (302.6 style)
  yours : Bool

def enlistOK (me : Nat) (c : C) : Bool := c.id != me && c.untapped && !c.attacking && c.canTap && c.yours

theorem not_self (c : C) : enlistOK c.id c = false := by simp [enlistOK]
theorem not_attacker (me : Nat) (c : C) (h : c.attacking = true) : enlistOK me c = false := by simp [enlistOK, h]
theorem sick_no (me : Nat) (c : C) (h : c.canTap = false) : enlistOK me c = false := by simp [enlistOK, h]
end CR.Enl

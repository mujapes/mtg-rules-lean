/-!
# 702.113 awaken N: alternative cost; if paid, also "put N +1/+1 counters on target land you
control and it becomes a 0/0 Elemental creature with haste. It's still a land." (permanent effect,
layer 4 type + layer 7b base P/T 0/0 + counters 7c... counters via 613.4c)
-/
namespace CR.Awk

structure L where
  land : Bool := true
  creature : Bool := false
  base : Int × Int := (0, 0)
  plus : Nat := 0
  haste : Bool := false

def awaken (n : Nat) (l : L) : L := { l with creature := true, base := (0, 0), plus := l.plus + n, haste := true }

theorem still_land (n : Nat) (l : L) : (awaken n l).land = l.land := rfl
theorem pt (n : Nat) (l : L) (h : l.plus = 0) : (awaken n l).base.1 + (awaken n l).plus = n := by simp [awaken, h]
/-- awakening the same land twice stacks counters (each awaken adds N) -/
theorem twice (n m : Nat) (l : L) : (awaken m (awaken n l)).plus = l.plus + n + m := rfl
end CR.Awk

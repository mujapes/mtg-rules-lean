import CR.SBAP1
/-!
# 613.7m: simultaneous timestamps in APNAP order (R39, GAPS 351, leaf part)

Order key for permanents: timestamp first; among equal timestamps the controller's APNAP rank
(101.4: active player 0, then turn order) and then the controller's chosen order `ch` (613.7m
"the controller chooses"). Wiring the key into every (ts, id) reader is the hub part (GAPS 351).
-/
namespace CR.TsApnap
open CR CR.SB

/-- 101.4 APNAP rank of player c with active player a among n players -/
def rank (n a c : Nat) : Nat := (c + n - a) % n

/-- 613.7m: p is earlier than q -/
def before (n a : Nat) (ch : Nat → Nat) (p q : Perm) : Bool :=
  p.ts < q.ts || (p.ts == q.ts && (rank n a p.ctrl < rank n a q.ctrl ||
    (rank n a p.ctrl == rank n a q.ctrl && ch p.id < ch q.id)))

theorem rank_active (n a : Nat) (ha : a < n) : rank n a a = 0 := by
  simp [rank, Nat.add_sub_cancel_left]

/-- different timestamps: the key is the plain timestamp order (613.7 unchanged) -/
theorem ts_first (n a ch) (p q : Perm) (h : p.ts < q.ts) : before n a ch p q = true := by
  simp [before, h]

/-- 613.7m: with equal timestamps, the active player's object precedes every other player's -/
theorem active_first (n a ch) (p q : Perm) (ha : a < n) (hts : p.ts = q.ts) (hp : p.ctrl = a)
    (hq : rank n a q.ctrl ≠ 0) : before n a ch p q = true := by
  have : rank n a p.ctrl = 0 := hp ▸ rank_active n a ha
  simp [before, hts, this, Nat.pos_of_ne_zero hq]

/-- irreflexive (a strict order) -/
theorem irrefl (n a ch) (p : Perm) : before n a ch p p = false := by simp [before]

end CR.TsApnap

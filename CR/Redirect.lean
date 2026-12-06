import CR.Prevent
/-!
# 614.9 redirection + 615.9 property-rechecking shields
* 614.9 redirection replaces the recipient. If either end is gone/no longer a damageable kind,
  or a player end has left the game, the effect does NOTHING: damage goes to the original recipient.
* 615.9 "damage from a source of your choice with property P": P is rechecked when the source
  would deal damage; no match = damage not prevented AND shield not used up.
-/
namespace CR.Redir
open CR.Prev

/-- redirect: `ok r` = r is still a legal damage recipient (on bf + right kind, or player in game) -/
def redirect (ok : Nat → Bool) (from_ to_ : Nat) (rcp : Nat) : Nat :=
  if rcp == from_ && ok from_ && ok to_ then to_ else rcp

theorem gone_target_nothing (ok : Nat → Bool) (f t : Nat) (h : ok t = false) : redirect ok f t f = f := by
  simp [redirect, h]

theorem gone_source_nothing (ok : Nat → Bool) (f t : Nat) (h : ok f = false) : redirect ok f t f = f := by
  simp [redirect, h]

theorem other_recipient (ok : Nat → Bool) (f t r : Nat) (h : r ≠ f) : redirect ok f t r = r := by
  simp [redirect]; intro e; exact absurd e h

/-- 615.9: shield gated by a recheck of the source's CURRENT properties -/
def gated (u : Bool) (hit : Bool) (d : Nat) (s : Sh) : Nat × Nat × Sh :=
  if hit then apply u d s else (d, 0, s)

theorem no_match_kept (u d s) : gated u false d s = (d, 0, s) := rfl

theorem match_same (u d s) : gated u true d s = apply u d s := rfl
end CR.Redir

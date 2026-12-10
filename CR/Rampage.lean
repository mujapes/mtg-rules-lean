import CR.Afflict
import CR.Bushido

/-!
# 702.23 Rampage

Done by Codex (GAPS 305). Rampage listens to the once-per-creature blocked event.
On resolution it takes a snapshot of the distinct blockers in the combat state.
The resulting layer-7c modifier retains that value until cleanup (702.23b).
The caller registers the trigger and adds the resolved modifier to its duration list.
-/
namespace CR.Rampage
open CR.Gm CR.GameValidStack

def pat : GPat := CR.Afflict.pat

/-- One entry per currently blocking creature, even when block pairs are duplicated. -/
def blockers (combat : CC) (src : Nat) : List Nat :=
  ((combat.blk.filter fun pair => pair.2 == src).map Prod.fst).eraseDups

def amount (combat : CC) (src n : Nat) : Nat :=
  n * ((blockers combat src).length - 1)

def modifier (combat : CC) (src stamp n : Nat) : DEff :=
  CR.Bushido.modifier src stamp (amount combat src n)

theorem on_blocked (o : GO) : pat o (.becomesBlocked o.p.id) = true :=
  CR.Afflict.triggers_self o

theorem pair_quiet (o : GO) (b a : Nat) : pat o (.blocks b a) = false := rfl

theorem no_extra (combat : CC) (src n : Nat) (h : (blockers combat src).length ≤ 1) :
    amount combat src n = 0 := by
  simp [amount, Nat.sub_eq_zero_of_le h]

theorem ignores_duplicates (combat : CC) (src b : Nat) :
    blockers { combat with blk := [(b, src), (b, src)] } src = [b] := by
  simp [blockers, List.eraseDups_cons]

theorem resolution_bonus (combat : CC) (base : Nat → Int × Int) (src stamp n : Nat) :
    ptOf base (live [modifier combat src stamp n]) src =
      ((base src).1 + amount combat src n, (base src).2 + amount combat src n) :=
  CR.Bushido.bonus base src stamp (amount combat src n)

theorem expires (ds : List DEff) (combat : CC) (src stamp n : Nat) :
    endEot (ds ++ [modifier combat src stamp n]) = endEot ds :=
  CR.Bushido.expires ds src stamp (amount combat src n)

theorem instances (k : Nat) : (kwPats (List.replicate k (.trig pat))).length = k :=
  kwPats_replicate pat k

end CR.Rampage

import CR.GameReplace
import CR.Cov616
/-!
# R112: 614.5 / 616.1a / 616.1e / 616.1f / 616.2 on the machine's replacement step (a LEAF)

The loop's `Gm.primR` runs every primitive event `q : Prim` through `Replace.replace pick rs q` and
performs the result. These are the standalone `CR.Replace`/`CR.Cov616` rules stated on that very
instance (events = the machine's `Prim`).
-/
namespace CR.ReplaceM
open CR CR.Gm

/-- the machine performs exactly the event the replacement process returns -/
theorem primR_performs (pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q q' : Prim)
    (h : (replace pick rs q).1 = some q') : primR pick rs src g q = prim src g q' := by
  simp [primR, h]

/-- THEOREM (614.5): on a machine event each replacement effect is used at most once:
the effects left unused are a sublist of those offered -/
theorem used_once (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (q : Prim) :
    (replace pick rs q).2.Sublist rs := replaceF_sublist pick rs.length rs q

/-- THEOREM (616.1a-d): a candidate for a machine event applies and is of the lowest class applicable -/
theorem lowest_first (rs : List (Rep Prim)) (q : Prim) (r : Rep Prim) (hr : r ∈ cands rs q) :
    r.applies q = true ∧ ∀ x ∈ rs, x.applies q = true → r.tier ≤ x.tier := cands_lowest rs q r hr

/-- THEOREM (616.1e): with all applicable effects in one class, any of them may be chosen -/
theorem any_same_tier (rs : List (Rep Prim)) (q : Prim) (r : Rep Prim) (hr : r ∈ rs) (ha : r.applies q = true)
    (ht : ∀ x ∈ rs, x.applies q = true → x.tier = r.tier) : r ∈ cands rs q :=
  Cov616.any_same_tier rs q r hr ha ht

/-- THEOREM (616.1f): after the chosen effect modifies the machine event, the process repeats on the
modified event with the unused effects -/
theorem repeat_step (pick : List (Rep Prim) → Prim → Nat) (n : Nat) (rs : List (Rep Prim)) (q q' : Prim)
    (c : Rep Prim) (cs : List (Rep Prim)) (hc : cands rs q = c :: cs)
    (hr : ((c :: cs).getD (pick (c :: cs) q) c).rewrite q = some q') :
    replaceF pick (n + 1) rs q = replaceF pick n (rs.filter (·.tag != ((c :: cs).getD (pick (c :: cs) q) c).tag)) q' :=
  Cov616.repeat_step pick n rs q q' c cs hc hr

/-- THEOREM (616.2): an unused effect that applies to the modified machine event is a candidate next -/
theorem becomes_applicable (rest : List (Rep Prim)) (q' : Prim) (x : Rep Prim) (hx : x ∈ rest)
    (ha : x.applies q' = true) : cands rest q' ≠ [] := Cov616.becomes_applicable rest q' x hx ha

end CR.ReplaceM

import CR.Game

namespace CR.ReplGame
open CR CR.Gm CR.ReplOne

/-- The tags recorded by the write-back trace, in the order used. -/
def traceTags (pick : List (Rep REv) → REv → Nat) (fuel : Nat) (rs : List (Rep REv)) (e : REv) :
    List Nat := (traceF pick fuel rs e).map (·.1)

/-- The event reducer's unused rows are exactly the input rows absent from the write-back trace. -/
theorem unused_eq_trace_filter (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) :
    (replaceF pick fuel rs e).2 = rs.filter (fun r => !(traceTags pick fuel rs e).contains r.tag) := by
  have trueFilter (l : List (Rep REv)) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr (by intros; rfl)
  induction fuel generalizing rs e with
  | zero =>
    simp [replaceF, traceTags, traceF, trueFilter]
  | succ n ih =>
    cases hc : cands rs e with
    | nil =>
      simp [replaceF, traceTags, traceF, hc, trueFilter]
    | cons c cs =>
      let r := (c :: cs).getD (pick (c :: cs) e) c
      cases hr : r.rewrite e with
      | none =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = none := hr
        simp only [replaceF, traceTags, traceF, hc, hr', List.map_cons, List.map_nil,
          List.contains_cons, List.contains_nil, Bool.or_false]
        rfl
      | some e' =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e' := hr
        simp only [replaceF, traceTags, traceF, hc, hr', List.map_cons, List.contains_cons, Bool.not_or]
        rw [ih, List.filter_filter]
        apply List.filter_congr
        intro q _
        simp only [traceTags]
        exact Bool.and_comm _ _

/-- Every tag in the trace belonged to an input row. -/
theorem traceTags_mem (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) (tag : Nat) (h : tag ∈ traceTags pick fuel rs e) :
    ∃ row ∈ rs, row.tag = tag := by
  induction fuel generalizing rs e with
  | zero => simp [traceTags, traceF] at h
  | succ n ih =>
    cases hc : cands rs e with
    | nil => simp [traceTags, traceF, hc] at h
    | cons c cs =>
      let row := (c :: cs).getD (pick (c :: cs) e) c
      have hrow : row ∈ rs := cands_sub _ _ _ (by
        rw [hc]
        exact getD_mem _ _ _ (by simp))
      cases hr : row.rewrite e with
      | none =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = none := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.map_nil, List.mem_singleton] at h
        exact ⟨row, hrow, h.symm⟩
      | some e' =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e' := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact ⟨row, hrow, h.symm⟩
        · obtain ⟨r, hm, he⟩ := ih _ _ h
          exact ⟨r, (List.mem_filter.mp hm).1, he⟩

/-- 614.5: the write-back trace never repeats an effect, even if supplied rows repeat a tag. -/
theorem traceTags_nodup (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) : (traceTags pick fuel rs e).Nodup := by
  induction fuel generalizing rs e with
  | zero => simp [traceTags, traceF]
  | succ n ih =>
    cases hc : cands rs e with
    | nil => simp [traceTags, traceF, hc]
    | cons c cs =>
      let row := (c :: cs).getD (pick (c :: cs) e) c
      cases hr : row.rewrite e with
      | none =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = none := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.map_nil]
        simp
      | some e' =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e' := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.nodup_cons]
        refine ⟨?_, ih _ _⟩
        intro h
        obtain ⟨r, hm, he⟩ := traceTags_mem pick n _ e' row.tag h
        have hf : (r.tag != row.tag) = true := (List.mem_filter.mp hm).2
        simp [he] at hf

/-- The unused rows returned for a game event and the rows its write-back sees come
from the same choice, with each chosen tag absent from the unused result. -/
theorem game_unused_eq_trace_filter (g : Game) (e : REv) :
    (repl (pickG g) (rows g) e).2 =
      (rows g).filter (fun row => !((traceG g e).map (·.1)).contains row.tag) :=
  unused_eq_trace_filter (pickG g) (rows g).length (rows g) e

theorem game_trace_tags_nodup (g : Game) (e : REv) :
    ((traceG g e).map (·.1)).Nodup :=
  traceTags_nodup (pickG g) (rows g).length (rows g) e

end CR.ReplGame

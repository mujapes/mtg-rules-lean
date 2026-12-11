import CR.CovW1c_K10
import CR.KwSearchLoop
import CR.KwActCounters
/-!
# W3 warm-up: keyword actions log their completion event on the machine (701.22d, 701.25c/d, 701.24e,
# 701.44b, 701.68d)

The machine's own actions (CovW1_K25.scryE, CovW1c_K25.surveilE/exploreE, KwSearchLoop.shuffleE,
KwActCounters.blightE) end with ONE completion event Event.ext 62 [verb, actor, amount] (ActEv): it is
the last event of the action and is logged whatever part of the process was possible (an empty
library included); scry 0 / surveil 0 log nothing. An ability that triggers "whenever a player
scries / surveils / shuffles / blights" or "whenever a permanent explores" is a trigger pattern on
that event, so it triggers after the process is complete.
-/
namespace CR.CovW3_W1a
open CR CR.Gm CR.GameValid CR.ActEv CR.CovW1_K25 CR.CovW1c_K25

/-- THEOREM (701.22d): a scry of n > 0 logs the scry event as its last event, after the whole process
(the two arrangements), even if the library had fewer than n cards or none -/
theorem scry_event_last (pl n : Nat) (bot : Nat → Bool) (key : Game → Nat → Nat) (g : Game) (hn : n ≠ 0) :
    ∃ g2 : Game, lib ((scryE pl n bot key).run g) pl = lib g2 pl ∧
      ((scryE pl n bot key).run g).evs = g2.evs ++ [.ext evTag [10, (pl : Int), (n : Int)]] := by
  obtain ⟨ids, g1, _, hr, _⟩ := scry_shape pl n bot key g
  refine ⟨(EffI.arrange pl (fun _ o => ids.contains o.p.id && bot o.p.id) false key).run g1, ?_, ?_⟩
  · rw [hr]; show ((ActEv.actEv 10 pl n).run _).objs.filter _ = _; rw [(actEv_objs 10 pl n _).1]; rfl
  · rw [hr]; exact actEv_last 10 pl n _ hn

/-- THEOREM (701.25d): a surveil of n > 0 logs the surveil event last, after the moves and the
arrangement, whatever was possible -/
theorem surveil_event_last (pl n : Nat) (gy : Nat → Bool) (key : Game → Nat → Nat) (g : Game) (hn : n ≠ 0) :
    ((surveilE pl n gy key).run g).evs = ((surveilCore pl n gy key).run g).evs ++ [.ext evTag [11, (pl : Int), (n : Int)]] ∧
    ((surveilE pl n gy key).run g).objs = ((surveilCore pl n gy key).run g).objs := by
  rw [surveil_run]; exact ⟨actEv_last 11 pl n _ hn, (actEv_objs 11 pl n _).1⟩

/-- THEOREM (701.25c): surveil 0 is no surveil: the game is unchanged and no surveil event occurs -/
theorem surveil_zero (pl : Nat) (gy : Nat → Bool) (key : Game → Nat → Nat) (g : Game) :
    (surveilE pl 0 gy key).run g = g := by
  rw [surveil_run, actEv_run, if_pos rfl]
  show (EffI.arrange pl (fun _ o => ([] : List Nat).contains o.p.id && !gy o.p.id) true key).run g = g
  show { g with objs := arrObjs g pl _ true (key g) } = g
  have e1 : g.objs.filter (fun o => isZ .library pl o && (([] : List Nat).contains o.p.id && !gy o.p.id)) = [] :=
    List.filter_eq_nil_iff.mpr (fun o _ => by simp)
  have e2 : g.objs.filter (fun o => !(isZ .library pl o && (([] : List Nat).contains o.p.id && !gy o.p.id))) = g.objs :=
    List.filter_eq_self.mpr (fun o _ => by simp)
  unfold arrObjs arrSel; rw [e1, e2]; simp

/-- THEOREM (701.44b): a permanent "explores" after the whole process: the explore event (explorer e)
is the last event, whatever the revealed card was or whether anything was possible -/
theorem explore_event_last (e : Nat) (gy : Bool) (g : Game) :
    ((exploreE e gy).run g).evs = ((exploreCore e gy).run g).evs ++ [.ext evTag [12, (e : Int), 1]] ∧
    ((exploreE e gy).run g).objs = ((exploreCore e gy).run g).objs := by
  rw [explore_run]; exact ⟨actEv_last 12 e 1 _ (by decide), (actEv_objs 12 e 1 _).1⟩

/-- THEOREM (701.24e, 701.24a): shuffling logs the shuffle event even when the library has zero or one
card (the event does not depend on the library's contents) -/
theorem shuffle_event (pl : Nat) (g : Game) :
    ((KwSearchLoop.shuffleE pl).run g).evs = ((EffI.bottom pl (fun _ => true)).run g).evs ++ [.ext evTag [13, (pl : Int), 1]] ∧
    ((KwSearchLoop.shuffleE pl).run g).objs = botObjs g pl (fun _ => true) :=
  ⟨actEv_last 13 pl 1 _ (by decide), (actEv_objs 13 pl 1 _).1⟩

/-- THEOREM (701.68d, 701.68a): blighting N > 0 puts the counters, then logs the blight event,
regardless of what the counter placement did (a creature already gone: no counter, event still) -/
theorem blight_event (pl src t n : Nat) (g : Game) (hn : n ≠ 0) :
    ((KwActCounters.blightE pl src t n).run g).evs = (runPrims src g [.minus t n]).evs ++ [.ext evTag [17, (pl : Int), (n : Int)]] ∧
    ((KwActCounters.blightE pl src t n).run g).objs = (runPrims src g [.minus t n]).objs :=
  ⟨actEv_last 17 pl n _ hn, (actEv_objs 17 pl n _).1⟩

/-- "whenever [a player] [verb]s": the trigger pattern on the completion event -/
def onAct (code : Nat) : Event → Bool
  | .ext t (c :: _) => t == evTag && c == (code : Int)
  | _ => false

/-- THEOREM: such a pattern matches the logged completion event and no other verb's -/
theorem onAct_iff (code c a n : Nat) : onAct code (.ext evTag [(c : Int), (a : Int), (n : Int)]) = true ↔ c = code := by
  simp [onAct]; omega

end CR.CovW3_W1a

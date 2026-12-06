import CR.GameValidStack
/-!
# Everything at once: the full validity statement for whole games
(leaf file: new whole-game results go here so edits rebuild only this file)
-/
namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- the full validity statement for one state, including priority bookkeeping -/
def Valid (n : Nat) (s : CC) : Prop := AllValid s ∧ PrioOK n s.c

theorem cplay_prio (R ctr cpy dest tgt legal X) : ∀ (ms : List CMove) (s : CC),
    PrioOK R.table.n s.c → PrioOK R.table.n (cplay R ctr cpy dest tgt legal X ms s).c
  | [], _, h => h
  | m :: ms, s, h => cplay_prio R ctr cpy dest tgt legal X ms _ (cmove_prio R ctr cpy dest tgt legal X m s h)

/-- MAIN THEOREM, full form: from a fresh game (objects 0..n-1, empty stack, no tokens,
priority with a seated player, no passes yet), every state reached by any non-empty input
sequence satisfies every invariant, including that priority, the active player and the pass
count always name real seats. -/
theorem no_invalid_game_state_full (R ctr cpy dest tgt legal X) (ms : List CMove) (s : CC) (hms : ms ≠ [])
    (hid : s.c.ps.s.g.objs.map (·.p.id) = List.range s.c.ps.s.g.objs.length)
    (hf : s.c.ps.s.g.fresh = s.c.ps.s.g.objs.length) (hst : s.c.ps.s.stack = []) (hp : s.c.ps.s.pend = [])
    (ht : ∀ o ∈ s.c.ps.s.g.objs, o.token = false) (hz : ∀ o ∈ s.c.ps.s.g.objs, o.zone ≠ .stack)
    (hpr : PrioOK R.table.n s.c) :
    Valid R.table.n (cplay R ctr cpy dest tgt legal X ms s) :=
  ⟨no_invalid_game_state R ctr cpy dest tgt legal X ms s hms hid hf hst hp ht hz,
   cplay_prio R ctr cpy dest tgt legal X ms s hpr⟩

end CR.GameValidAll

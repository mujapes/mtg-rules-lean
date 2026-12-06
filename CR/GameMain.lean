import CR.SeatOK
/-!
# THE MAIN THEOREM: no input sequence ever leads to an invalid game state

Over the full game flow `lrun` (turn steps 500-514, priority 117, casting/abilities/mana,
combat 506-511 incl. multiplayer attack targets, SBAs + triggers before every priority 117.5,
replacement effects 614, targets 608.2b, counters/copies 701.6/707.10, 800.4a players leaving,
104.2a game end), every state reachable from a fresh game satisfies ALL of:
* Inv     ids unique and below the fresh counter, every spell entry backed by its card,
          no token on the stack, triggers waiting are never spells, tokens only on the battlefield
* Valid₆  no card on the stack without its spell entry
* CombatOK combat only names battlefield permanents, blocks name current attackers
* PrioOK  holder / active player / pass count are real seats; active player < n
* Settled whenever a player could hold priority, no SBA applies and no trigger waits
* Seats   every object's owner and controller is a seated player
-/
namespace CR.GameMain
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK

def GameOK (n : Nat) (s : FC) : Prop := FCOK s ∧ FCPrio n s ∧ Settled s ∧ Seats n s.cc.c.ps.s.g

/-- every input sequence keeps every invariant -/
theorem lrun_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (is : List FIn) (s : FC) (h : GameOK R.table.n s) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have r := lrun_all R ctr cpy dest tgt legal X a is s h1 h2 h3
  exact ⟨r.1, r.2.1, r.2.2, lrun_seats R hR X hX ctr cpy dest tgt legal a is s h4⟩

/-- a fresh game: objects numbered 0..k-1, nothing on the stack, no triggers waiting, no tokens,
no combat, priority bookkeeping in range, no SBA pending, every owner/controller seated -/
structure Fresh (n : Nat) (s : FC) : Prop where
  ids    : s.cc.c.ps.s.g.objs.map (·.p.id) = List.range s.cc.c.ps.s.g.objs.length
  fresh  : s.cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.objs.length
  stack  : s.cc.c.ps.s.stack = []
  pend   : s.cc.c.ps.s.pend = []
  tokens : ∀ o ∈ s.cc.c.ps.s.g.objs, o.token = false
  zones  : ∀ o ∈ s.cc.c.ps.s.g.objs, o.zone ≠ .stack
  atk    : s.cc.atk = []
  blk    : s.cc.blk = []
  prio   : FCPrio n s
  sba    : Gm.applies s.cc.c.ps.s.g = false
  seats  : Seats n s.cc.c.ps.s.g

theorem fresh_ok (n : Nat) (s : FC) (h : Fresh n s) : GameOK n s := by
  refine ⟨⟨start_inv _ h.ids h.fresh h.stack h.pend h.tokens, ?_, ?_⟩, h.prio, ?_, h.seats⟩
  · intro o ho hz; exact absurd hz (h.zones o ho)
  · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rw [h.atk] at ha; cases ha
    · rw [h.blk] at hb; cases hb
  · intro _; exact ⟨h.sba, h.pend⟩

/-- THEOREM (headline): from a fresh game, with effects that only name seated players, NO
sequence of inputs (legal or not, any length, any choices) reaches an invalid game state -/
theorem no_invalid_game_state_ever (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is s) :=
  lrun_ok R hR X hX ctr cpy dest tgt legal a is s (fresh_ok _ s hs)


/-! ## 110.2a "return it to the battlefield under YOUR control"

`EffI.under e pl` runs `e` (reanimate: `.first q .battlefield`; flicker in place:
`.leave t .battlefield`) and the object it creates (id = the old counter) is pl's. Covered
by every theorem above, since it is just another effect-language instruction. -/

/-- 110.2a: the object the effect put onto the battlefield is controlled by the named player -/
theorem under_ctrl (e : EffI) (pl : Nat) (g : Game) (o : GO) (ho : o ∈ (e.run g).objs)
    (hi : o.p.id = g.fresh) (hz : o.zone = .battlefield) :
    ∃ o' ∈ ((EffI.under e pl).run g).objs, o'.p.id = g.fresh ∧ o'.zone = .battlefield ∧ o'.p.ctrl = pl := by
  refine ⟨{ o with p := gainCtl o.p pl }, ?_, by simp [hi], hz, ?_⟩
  · simp only [EffI.run, onObj, List.mem_map]; exact ⟨o, ho, by simp [hi, hz]⟩
  · show (gainCtl o.p pl).ctrl = pl
    unfold gainCtl; split
    · rename_i h; exact beq_iff_eq.mp h
    · rfl

/-- 110.2a: nothing else changes hands -/
theorem under_others (e : EffI) (pl : Nat) (g : Game) (o : GO) (ho : o ∈ (e.run g).objs)
    (hi : o.p.id ≠ g.fresh) : o ∈ ((EffI.under e pl).run g).objs := by
  simp only [EffI.run, onObj, List.mem_map]; exact ⟨o, ho, by simp [hi]⟩

end CR.GameMain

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
  outz   : ∀ o ∈ s.cc.c.ps.s.g.objs, o.zone ≠ .outside   -- 400.11a: sideboard cards live in Game.outside, not objs
  atk    : s.cc.atk = []
  blk    : s.cc.blk = []
  prio   : FCPrio n s
  sba    : Gm.applies s.cc.c.ps.s.g = false
  seats  : Seats n s.cc.c.ps.s.g

theorem fresh_ok (n : Nat) (s : FC) (h : Fresh n s) : GameOK n s := by
  refine ⟨⟨start_inv _ h.ids h.fresh h.stack h.pend h.tokens h.outz, ?_, ?_⟩, h.prio, ?_, h.seats⟩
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
    (hi : o.p.id = g.fresh) (hz : o.zone = .battlefield) (hl : liveP g pl = true) :
    ∃ o' ∈ ((EffI.under e pl).run g).objs, o'.p.id = g.fresh ∧ o'.zone = .battlefield ∧ o'.p.ctrl = pl := by
  refine ⟨{ o with p := gainCtl o.p pl }, ?_, by simp [hi], hz, ?_⟩
  · simp only [EffI.run, hl, Bool.true_eq_false, ↓reduceIte, onObj, List.mem_map]; exact ⟨o, ho, by simp [hi, hz]⟩
  · show (gainCtl o.p pl).ctrl = pl
    unfold gainCtl; split
    · rename_i h; exact beq_iff_eq.mp h
    · rfl

/-- 110.2a: nothing else changes hands -/
theorem under_others (e : EffI) (pl : Nat) (g : Game) (o : GO) (ho : o ∈ (e.run g).objs)
    (hi : o.p.id ≠ g.fresh) (hl : liveP g pl = true) : o ∈ ((EffI.under e pl).run g).objs := by
  simp only [EffI.run, hl, Bool.true_eq_false, ↓reduceIte, onObj, List.mem_map]; exact ⟨o, ho, by simp [hi]⟩

/-! ## "that card" (400.7, 610.3): `EffI.bind e k` hands k the new id of what e moved -/

/-- a query that matches something always moves it: the moved card is in zone z with id f -/
theorem firstTo_hit (p : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO), (∃ x ∈ l, p x = true) →
    ∃ r, firstTo p z f l = some r ∧ ∃ y ∈ r.1, y.p.id = f ∧ y.zone = z
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | o :: os, ⟨x, hx, hpx⟩ => by
    unfold firstTo; split
    · exact ⟨_, rfl, _, List.mem_cons_self .., by simp, rfl⟩
    · rename_i hn
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hpx hn
      · obtain ⟨r, hr, y, hy, hyi, hyz⟩ := firstTo_hit p z f os ⟨x, hx, hpx⟩
        exact ⟨(o :: r.1, r.2), by simp [hr], y, List.mem_cons_of_mem _ hy, hyi, hyz⟩

/-- "Exile target permanent, then return that card to the battlefield under pl's control" -/
def blink (t pl : Nat) : EffI :=
  .bind (.leave t .exile) (fun n => .under (.first (fun o => o.p.id == n) .battlefield) pl)

/-- THEOREM: blinking a permanent that is there returns it, as a new object, under pl's control -/
theorem blink_ctrl (g : Game) (t pl : Nat) (o : GO) (hf : findBf g t = some o) (hn : o.p.nonperm = false)
    (ht : o.token = false) (hl : liveP g pl = true) (hc : o.cvo = none) (hnr : o.nrm = none) :   -- W1: not a copy, one set of characteristics (leaveP keeps p)
    ∃ o' ∈ ((blink t pl).run g).objs, o'.zone = .battlefield ∧ o'.p.ctrl = pl := by
  let g1 := StickerClock.renewMoved g (moveBf g t .exile)
  let q : GO → Bool := fun o => o.p.id == g.fresh
  have hrun : (blink t pl).run g = (EffI.under (.first q .battlefield) pl).run g1 := rfl
  -- the exiled card is in g1 with id g.fresh
  have hx : ∃ x ∈ g1.objs, (fun o => o.zone != .stack && (nbfx .battlefield o && q o)) x = true := by
    refine ⟨{ o with zone := .exile, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o .exile, ts := g.fresh }).reborn }, ?_, by simp_all [q, nbfx, fixd, nbf, SB.Perm.reborn, SB.Perm.nonperm]⟩
    simp [g1, StickerClock.renewMoved, moveBf, hf]
  obtain ⟨r, hr, y, hy, hyi, hyz⟩ := firstTo_hit _ .battlefield g1.fresh g1.objs hx
  let entrant := entFix (entryChoiceInput g1 { g1 with objs := r.1, fresh := g1.fresh + 1, evs := g1.evs ++ [r.2] }) y
  have hy' : entrant ∈ ((EffI.first q .battlefield).run g1).objs := by
    simp only [EffI.run, if_neg (show ¬(Zone.battlefield = Zone.stack ∨ Zone.battlefield = Zone.outside) by decide), moveFirst, hr]
    unfold entZ; rw [if_pos ⟨rfl, by simp⟩]; exact List.mem_map_of_mem hy
  obtain ⟨o', ho', _, hz, hc⟩ := under_ctrl _ pl g1 entrant hy' (by simpa [entrant] using hyi) (by simpa [entrant] using hyz) (by show liveP (moveBf g t .exile) pl = true; unfold moveBf; split <;> exact hl)
  exact ⟨o', hrun ▸ ho', hz, hc⟩

/-- "Return target card to the battlefield under pl's control". The card is named by its id, so
608.2b masking (TargetMask) drops the move if the target became illegal. -/
def reanimate (t pl : Nat) : EffI := .under (.move t .battlefield) pl

/-- THEOREM: a reanimate target that is still around (not a spell on the stack) comes back
onto the battlefield, as a new object, under pl's control -/
theorem reanimate_ctrl (g : Game) (t pl : Nat) (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = t)
    (hz : o.zone ≠ .stack) (hn : o.p.nonperm = false) (hfx : fixd o = false) (hl : liveP g pl = true) :
    ∃ o' ∈ ((reanimate t pl).run g).objs, o'.zone = .battlefield ∧ o'.p.ctrl = pl := by
  have hx : ∃ x ∈ g.objs, (fun o => o.zone != .stack && (nbfx .battlefield o && o.p.id == t)) x = true :=
    ⟨o, ho, by simp [nbfx, nbf, hi, hz, hn, hfx]⟩
  obtain ⟨r, hr, y, hy, hyi, hyz⟩ := firstTo_hit _ .battlefield g.fresh g.objs hx
  let entrant := entFix (entryChoiceInput g { g with objs := r.1, fresh := g.fresh + 1, evs := g.evs ++ [r.2] }) y
  have hy' : entrant ∈ ((EffI.move t .battlefield).run g).objs := by
    simp only [EffI.run, canMoveCard_other .battlefield _ (by decide), if_neg (show ¬(Zone.battlefield = Zone.stack ∨ Zone.battlefield = Zone.outside) by decide), moveFirst, hr]
    unfold entZ; rw [if_pos ⟨rfl, by simp⟩]; exact List.mem_map_of_mem hy
  obtain ⟨o', ho', _, hz', hc⟩ := under_ctrl _ pl g entrant hy' (by simpa [entrant] using hyi) (by simpa [entrant] using hyz) hl
  exact ⟨o', ho', hz', hc⟩

/-- THEOREM (608.2b): an illegal reanimate target is not moved; the effect acts on nothing -/
theorem reanimate_illegal (tgt : List Tgt) (legal : Tgt → Bool) (t pl : Nat)
    (ht : Tgt.obj t ∈ tgt) (hl : legal (.obj t) = false) (x : Tgt) :
    ¬ (maskE tgt legal (reanimate t pl)).Acts x := by
  simp [maskE, reanimate, EffI.mask, EffI.Acts, tmask, ht, hl]

end CR.GameMain

import CR.RestartSub
/-!
# W4 K29: restarting the game and subgames (CR/RestartSub) on whole game states
-/
namespace CR.CovW4_K29
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Pregame CR.CZDeck CR.PregameV CR.RestartSub

/-- THEOREM (728.1a): the starting player of the restarted game is the controller of the spell or
ability that restarted it -/
theorem restart_start (c : Cfg) (n ctl : Nat) (ex sh0 ml) (s : FC) :
    (restart c n ctl ex sh0 ml s).pos.active = ctl % n ∧ (restart c n ctl ex sh0 ml s).cc.c.ps.holder = ctl % n := by
  simp [restart, pregameV, startOf, setGame]

/-- 728.1 and 728.4: the restarted game begins its first untap with an empty
stack. Its only waiting triggers come from its own opening-hand actions. -/
theorem restart_new (c : Cfg) (n ctl : Nat) (ex sh0 ml) (s : FC) :
    let nextCfg := { c with power := some ctl, cmdrs := c.cmdrs.filter (fun i => !ex.contains i) }
    (restart c n ctl ex sh0 ml s).turnNo = 1 ∧ (restart c n ctl ex sh0 ml s).pos.turn = 1 ∧
    (restart c n ctl ex sh0 ml s).pos.step = .untap ∧
    (restart c n ctl ex sh0 ml s).cc.c.ps.s.stack = [] ∧
    (restart c n ctl ex sh0 ml s).cc.c.ps.s.pend =
      (pregameSetup nextCfg n sh0 ml (restartG ex s.cc.c.ps.s.g)).2 := by
  simp [restart, pregameV, clearFC, setGame]

/-- THEOREM (728.2): every card of the restarted game (in any zone, phased out or nontraditional
included) that is not exempted starts the new game in its owner's library, owned and controlled by its
owner -/
theorem restart_cards (ex : List Nat) (g : Game) (o : GO) (ho : o ∈ g.objs) (hl : inGame g o.owner = true) (hc : isCardO o = true)
    (hx : ex.contains o.p.id = false) :
    ∃ x ∈ (restartG ex g).objs, x.p.id = (leaveP o o.p).id ∧ x.zone = .library ∧ x.owner = o.owner ∧ x.p.ctrl = o.owner := by
  refine ⟨toDeck o, ?_, rfl, rfl, rfl, rfl⟩
  simp only [restartG, restartObjs, List.mem_map, List.mem_filter]
  exact ⟨o, ⟨⟨ho, hl⟩, hc⟩, by simp only [hx, Bool.false_eq_true, ite_false]⟩

/-- THEOREM (728.1, 111.7, 114): tokens, emblems and copies of spells do not exist in the new game -/
theorem restart_no_tokens (ex : List Nat) (g : Game) (x : GO) (hx : x ∈ (restartG ex g).objs) :
    x.token = false ∧ x.emblem = false := by
  simp only [restartG, restartObjs, List.mem_map, List.mem_filter] at hx
  obtain ⟨o, ⟨_, hc⟩, rfl⟩ := hx
  simp only [isCardO, Bool.and_eq_true, Bool.not_eq_true'] at hc
  split <;> simp [toDeck, hc.1.1, hc.1.2]

/-- THEOREM (728.5): an exempted card is not put into its owner's deck: it stays the object it was -/
theorem restart_exempt (ex : List Nat) (g : Game) (o : GO) (ho : o ∈ g.objs) (hl : inGame g o.owner = true) (hc : isCardO o = true)
    (hx : ex.contains o.p.id = true) : o ∈ (restartG ex g).objs := by
  simp only [restartG, restartObjs, List.mem_map, List.mem_filter]
  exact ⟨o, ⟨⟨ho, hl⟩, hc⟩, by simp only [hx, ite_true]⟩

/-- THEOREM (728.5a): an exempted commander is not put into the command zone by the new game's set-up,
but stays its deck's commander (its designation is kept on the object) -/
theorem restart_cmdr_exempt (c : Cfg) (ex : List Nat) (i : Nat) (hx : ex.contains i = true) :
    i ∉ (c.cmdrs.filter (fun i => !ex.contains i)) := by
  simp [List.contains_iff_mem.mp hx]

theorem restart_cmdr_kept (ex : List Nat) (g : Game) (o : GO) (ho : o ∈ g.objs) (hl : inGame g o.owner = true) (hc : isCardO o = true) :
    ∃ x ∈ (restartG ex g).objs, x.cmdr = o.cmdr := by
  by_cases hx : ex.contains o.p.id = true
  · exact ⟨o, restart_exempt ex g o ho hl hc hx, rfl⟩
  · refine ⟨toDeck o, ?_, rfl⟩
    simp only [restartG, restartObjs, List.mem_map, List.mem_filter]
    exact ⟨o, ⟨⟨ho, hl⟩, hc⟩, by simp only [hx, Bool.false_eq_true, ite_false]⟩

/-- THEOREM (104.6, 728.7, 801.17): every player still in the game when it restarts (whatever their range
of influence) is in the new game, and only they: the seats are kept and who had left stays out -/
theorem restart_players (ex : List Nat) (g : Game) :
    (restartG ex g).pls.length = g.pls.length ∧
    ∀ i (hi : i < g.pls.length), ((restartG ex g).pls[i]'(by simpa [restartG] using hi)).lost = (g.pls[i]'hi).lost := by
  refine ⟨by simp [restartG], fun i hi => ?_⟩
  simp [restartG, newPl]

/-- THEOREM (728.1): nothing the old game created survives: no continuous effect, delayed trigger or
designation record of it is in the new game -/
theorem restart_no_effects (ex : List Nat) (g : Game) :
    (restartG ex g).ceffs = [] ∧ (restartG ex g).kweffs = [] ∧ (restartG ex g).teffs = [] ∧
    (restartG ex g).pteffs = [] ∧ (restartG ex g).ctleffs = [] ∧ (restartG ex g).dnew = [] ∧
    (restartG ex g).evs = [] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- THEOREM (728.6): restarting a subgame leaves the main game as it was -/
theorem restart_sub_main (c : Cfg) (n ctl ex sh0 ml) (x : Sub) : (restartSub c n ctl ex sh0 ml x).main = x.main := rfl

/-! ## subgames -/

/-- THEOREM (730.2): each player's main-game library cards are the subgame's library cards -/
theorem sub_library (g : Game) (o : GO) (ho : o ∈ g.objs) (hz : o.zone = .library) : o ∈ (subG g).objs := by
  simp [subG, takes, ho, hz]

/-- THEOREM (730.2b, 730.2c): vanguards and commanders in the main-game command zone move to the subgame -/
theorem sub_command (g : Game) (o : GO) (ho : o ∈ g.objs) (hz : o.zone = .command)
    (hc : o.cmdr.isSome = true ∨ o.p.ctype.testBit SB.CT.vanguard = true) :
    o ∈ (subG g).objs ∧ o ∉ (mainLeft g).objs := by
  have ht : takes g o = true := by rcases hc with h | h <;> simp [takes, hz, h]
  exact ⟨by simp [subG, ho, ht], by simp [mainLeft, ht]⟩

/-- THEOREM (730.2a): the supplementary decks go to the subgame; the face-up nontraditional cards stay
in the main-game command zone -/
theorem sub_decks (g : Game) (k pl : Nat) : deck (subG g) k pl = deck g k pl ∧ ups (subG g) k pl = [] := by
  constructor
  · simp [deck, getL, subG]
  · simp [ups, getL, subG, upTag, Gm.faceUpCommandTag, deckTag]

/-- THEOREM (730.4, 730.2): every other main-game object, and every card outside the main game, is
outside the subgame -/
theorem sub_outside (g : Game) (o : GO) (ho : o ∈ g.objs ∨ o ∈ g.outside) (ht : o ∈ g.outside ∨ takes g o = false) :
    o ∈ (subG g).outside := by
  simp only [subG, List.mem_append, List.mem_filter]
  rcases ht with h | h
  · exact Or.inr h
  · rcases ho with h' | h'
    · exact Or.inl ⟨h', by simp [h]⟩
    · exact Or.inr h'

/-- THEOREM (730.4b, 730.1b): no main-game counter on a player and no main-game effect is part of the
subgame; the main game keeps its own -/
theorem sub_fresh (g : Game) :
    (∀ p k, (subG g).pctr p k = 0) ∧ (∀ p ∈ (subG g).pls, p.poison = 0) ∧
    (subG g).ceffs = [] ∧ (subG g).kweffs = [] ∧ (subG g).teffs = [] ∧ (subG g).pteffs = [] ∧
    (subG g).gT = [] ∧ (subG g).kwT = g.kwT ∧
    (mainLeft g).pctr = g.pctr ∧ (mainLeft g).pls = g.pls ∧ (mainLeft g).ceffs = g.ceffs := by
  refine ⟨fun _ _ => rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro p hp; simp only [subG, List.mem_map] at hp; obtain ⟨q, _, rfl⟩ := hp; rfl

/-- THEOREM (730.1a, 730.5): while the subgame runs the main game is discontinued (its step, priority
and stack are as they were); at the end of the subgame it continues from that point -/
theorem sub_main_waits (c : Cfg) (n sh0 ml) (s : FC) :
    (subStart c n sh0 ml s).main.pos = s.pos ∧ (subStart c n sh0 ml s).main.cc.c.ps.s.stack = s.cc.c.ps.s.stack ∧
    (subEnd (subStart c n sh0 ml s)).pos = s.pos ∧ (subEnd (subStart c n sh0 ml s)).cc.c.ps.s.stack = s.cc.c.ps.s.stack :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The return step keeps ordinary deck cards and the designated
command objects. Supplementary deck objects use their own return path. -/
theorem sub_end_cards (x : Sub) (o : GO) (ho : o ∈ x.sub.cc.c.ps.s.g.objs) (hc : isCardO o = true)
    (ordinary : isSupplementaryMember x.main.cc.c.ps.s.g o.p.id = false) :
    (o.zone ≠ .command → o.p.nontrad = false → toDeck o ∈ (subEnd x).cc.c.ps.s.g.objs) ∧
    (o.zone = .command → returnsFromCommand o = true → o ∈ (subEnd x).cc.c.ps.s.g.objs) := by
  have hb : ∀ y, back o = some y → y ∈ (subEnd x).cc.c.ps.s.g.objs := by
    intro y hy
    simp only [subEnd, setGame, List.mem_append, List.mem_filterMap]
    exact Or.inr ⟨o, ho, by simp [returnSupplementary, hc, ordinary, hy]⟩
  constructor
  · intro hz hn; apply hb; simp [back, hc, hz, hn]
  · intro hz returns; apply hb; simp [back, hc, hz, returns]

theorem sub_supplementary_returns (x : Sub) (o : GO) (ho : o ∈ x.sub.cc.c.ps.s.g.objs)
    (card : isCardO o = true) (member : isSupplementaryMember x.main.cc.c.ps.s.g o.p.id = true) :
    { toDeck o with zone := .command } ∈ (subEnd x).cc.c.ps.s.g.objs := by
  simp only [subEnd, setGame, List.mem_append, List.mem_filterMap]
  exact Or.inr ⟨o, ho, by simp [returnSupplementary, card, member]⟩

theorem sub_end_gone (x : Sub) (o : GO) (hc : isCardO o = false) : back o = none := by simp [back, hc]

/-- THEOREM (730.6): a subgame of a subgame: the existing subgame is the main game of the new one, and
it continues from where it was when the inner subgame ends -/
theorem sub_nested (c : Cfg) (n sh0 ml) (x : Sub) :
    (subStart c n sh0 ml x.sub).main.pos = x.sub.pos ∧ (subEnd (subStart c n sh0 ml x.sub)).pos = x.sub.pos := ⟨rfl, rfl⟩

end CR.CovW4_K29

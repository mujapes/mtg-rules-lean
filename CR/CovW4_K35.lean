import CR.PregameV
import CR.SpecialLater
/-!
# W4 K35 Vanguard / Conspiracy on the loop: the conspiracy special action (Rules.sa = PregameV.consUp),
command-zone abilities (Gm.hasAbil)
-/
namespace CR.CovW4_K35
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CZDeck CR.PregameV

/-- THEOREM (313.4, 902.7, 315.5, 901.7, 904.8): a vanguard, conspiracy, plane, phenomenon or scheme card
in the command zone that is not face down has functioning abilities there (the trigger collector reads it,
Gm.hasAbil); while face down it has none (315.5b) -/
theorem cmd_functions (g : Game) (o : GO) (hz : o.zone = .command) (hn : o.p.nontrad = true)
    : Gm.hasAbil g o = true := by
  simp [Gm.hasAbil, Gm.cmdAbil, hz, hn]

theorem facedown_silent (g : Game) (o : GO) (k : Nat) (hd : g.down.any (·.1 == o.p.id) = true)
    (ha : (UNow.abilityLines g).filterMap (UNow.uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    Gm.trigHas g o k = false := by
  apply Gm.trigHas_none
  have hv := Gm.abF3_pass g o ha hl
  simp only [abF3, UNow.cvOf, Prod.mk.injEq] at hv
  rw [hv.1]; simp [downNow, hd]

/-- THEOREM (116.2j, 702.106c, 905.4a): turning a face-down conspiracy face up is a special action its
controller may take whenever they hold priority (any step, stack empty or not): the loop takes it and the
card leaves the face-down record, keeping its zone, and gets a new timestamp (613.7j); the move is logged -/
theorem consUp_taken (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hk : R.sa i = consUp i)
    (hd : s.cc.c.ps.stepDone = false) (hh : pl = s.cc.c.ps.holder)
    (ho : (consUp i).ok s.pos s.cc.c.ps.s.g pl = true) :
    fcstep R ctr cpy dest tgt legal X a s (.sa pl i) =
      { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc
                     { s.cc with c := setGame ((consUp i).run pl s.cc.c.ps.s.g) s.cc.c } } := by
  rw [SpecialLater.sa_step R ctr cpy dest tgt legal X a s pl i hd]; unfold SpecialLater.saRes
  rw [hk]
  subst hh
  have ready : specialActionReady (consUp i) s.pos s.cc.c s.cc.c.ps.holder = true := by
    simp [specialActionReady, consUp, SAct.ok] at ho ⊢
    exact ho
  rw [if_pos ready]
  rfl

theorem consUp_run (pl i : Nat) (g : Game) :
    ((consUp i).run pl g).down.any (·.1 == i) = false ∧
    ((consUp i).run pl g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (∀ o ∈ ((consUp i).run pl g).objs, o.p.id = i → o.p.ts = g.fresh) ∧
    ((consUp i).run pl g).evs = g.evs ++ [Event.ext consTag [(i : Int)]] := by
  refine ⟨?_, ?_, ?_, by simp [SAct.run, consUp]⟩
  · simp [SAct.run, consUp, List.any_filter]
  · simp only [SAct.run, consUp, List.map_map]; apply List.map_congr_left; intro o _
    simp only [Function.comp]; split <;> rfl
  · intro o ho hi; simp only [SAct.run, consUp, List.mem_map] at ho
    obtain ⟨x, _, rfl⟩ := ho; split at hi <;> simp_all

/-- THEOREM (116.2j, 905.4a): only its controller can turn it face up, and only while it is face down -/
theorem consUp_needs (pl i : Nat) (g : Game) (pos : TurnPos) (h : (consUp i).ok pos g pl = true) :
    (∃ o ∈ g.objs, o.p.id = i ∧ o.zone = .command ∧ o.p.ctrl = pl) ∧ g.down.any (·.1 == i) = true := by
  simp only [consUp, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨o, ho, ⟨⟨⟨h1, h2⟩, h3⟩, _⟩⟩, h4⟩ := h
  exact ⟨⟨o, ho, h1, h2, h3⟩, by simpa using h4⟩

/-- A reveal consumes its timestamp without changing the card's identity. -/
theorem consUp_fresh (pl i : Nat) (g : Game) :
    ((consUp i).run pl g).fresh = g.fresh + 1 := rfl

/-- If two conspiracies are revealed in succession, the second gets the later timestamp. -/
theorem consUp_later (g : Game) (pl i pl' j : Nat)
    (o : GO) (ho : o ∈ ((consUp j).run pl' ((consUp i).run pl g)).objs)
    (hj : o.p.id = j) : g.fresh < o.p.ts := by
  rw [(consUp_run pl' j ((consUp i).run pl g)).2.2.1 o ho hj, consUp_fresh]
  exact Nat.lt_succ_self _

#guard
  let p : SB.Perm :=
    { id := 2, ctrl := 0, name := 19, tough := 0, damage := 0, dt := false,
      legend := false, creatureOrBattle := false, ctype := 2 ^ SB.CT.conspiracy }
  let card : GO := { p := p, zone := .command, owner := 0 }
  let place : TurnPos := ⟨1, 0, .upkeep⟩
  let game : Game :=
    { objs := [card], pls := [], fresh := 3, down := [fdRow 2],
      tbase := fun name => if name == 19 then ⟨p.ctype, false, []⟩ else ⟨0, false, []⟩ }
  let refresh := lay anyT tyGT fun _ o => (o.p.power, o.p.tough)
  let before := refresh game
  let up := (consUp 2).run 0 before
  (before.objs.head?).any (fun o => (tyGT before o).ctype == 0 &&
    !(tyGT before o).cre && o.p.ctype.testBit SB.CT.conspiracy) &&
    (consUp 2).ok place before 0 &&
    (up.objs.head?).any (fun o => (tyGT up o).ctype.testBit SB.CT.conspiracy)

end CR.CovW4_K35

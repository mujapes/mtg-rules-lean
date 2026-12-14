import CR.GameRules
import CR.Investigate
import CR.ActLimit
import CR.CovR92
/-!
# R93: the R92 timing flag tied to the loop; loyalty abilities (606.2); investigate (701.16);
# reveal and look (unblock-plan row 5: 701.20, 701.20b, 701.20c, 701.20e)

Hub batch R93: `Game.rvl` (cards revealed or looked at: (object id, none = shown to all players,
some p = shown only to player p)), written by the reveal / look effects below (`EffI.book`, run by the
loop's resolution like every effect), never by a zone change.

* A1 (GAPS 366, R92 weak spot): CR/CovR92.main_phase_only took the cast's main-phase flag as a free
  parameter. The whole-game loop (`GameRules.rstep`, `CastGate.cstep`) runs every step under
  `CastGate.rulesAt R P s`, whose `main` is `isMainStep s` (the current step is main1/main2); both cast
  paths of the step read it (`Move.cast` via Move.apply_cast; the loop's `castC` rebinds only cost and
  sorc of the rules it was given, GameValidAllP4.fcstep). `loop_main_flag` / `main_phase_loop` /
  `main_phase_move` state 505.6a / 307.1 with the flag computed from the loop's own position.
* 606.2   the loop treats an activated ability as a loyalty ability exactly when its cost has the
          loyalty part (`Ab.loy`, the [+N]/[-N]/[0] symbol): 606.3's once-per-turn limit binds those
          and only those (`loyalty_iff_symbol`, `no_symbol_not_loyalty`, `no_symbol_not_counted`), and
          the step refuses such a blocked input (`loop_refuses_used`). "Normally only planeswalkers
          have loyalty abilities" is card data, not a rule the machine enforces (not claimed).
* 701.16  investigate N times = N separate Clue creations: N new token objects under the player, one
          creation event each, nothing existing changes (`investigate_n`)
* 701.20  reveal = show the card to all players (`reveal_shows`)
* 701.20b revealing does not move the card: the game's objects (ids, zones) are unchanged (`reveal_stays`)
* 701.20c a card already revealed is revealed again (one more reveal, not a no-op) (`reveal_again`)
* 701.20e look = the same, shown to the one player only: the others' view does not change (`look_*`)
-/
namespace CR.CovR93
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.CastGate CR.GameRules

/-! ## A1: the main-phase flag of the loop's casts is the loop's own step (505.6a, 307.1) -/

/-- the whole-game loop step runs the game step under `rulesAt R P s`, and the main-phase flag of those
rules is computed from the loop's current step (main1 or main2), not given from outside -/
theorem loop_main_flag (R : Rules) (D : DeclGate.DRules) (P : CPerm) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)
    (s : FC) (i : FIn) :
    rstep R D P ctr cpy dest tgt legal X a s i =
      (if DeclGate.gate D s i && cgate P s i && passOK D s i then
        lstep (rulesAt R P s) ctr cpy dest tgt legal X a s (declareOnPass D s i) else s) ∧
    ((rulesAt R P s).main = true ↔ (s.pos.step = .main1 ∨ s.pos.step = .main2)) := by
  refine ⟨rfl, ?_⟩
  simp only [rulesAt, isMainStep, Bool.or_eq_true, beq_iff_eq]

/-- 505.6a: in a loop state whose step is not a main phase, the core cast under the loop's rules of
that state refuses a sorcery-timing spell (`sorc` in force: no flash permission lifts it), unless an
effect is letting the player cast it right now (608.2g Game.fcast) -/
theorem main_phase_loop (R : Rules) (P : CPerm) (s : FC) (cost : Nat → Cost) (c : CS) (pl i : Nat) (o : GO)
    (hm : s.pos.step ≠ .main1 ∧ s.pos.step ≠ .main2)
    (hf : findCast c.ps.s.g pl i = some o) (hs : (rulesAt R P s).sorc o.p.name = true)
    (hfree : freeFor c.ps.s.g pl i = false) :
    Gm.cast cost (rulesAt R P s).sorc (rulesAt R P s).main c pl i = c := by
  have h0 : (rulesAt R P s).main = false := by
    simp only [rulesAt, isMainStep, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact hm
  rw [h0]; exact CovR92.main_phase_only cost _ c pl i o hf hs hfree

/-- 505.6a: the same for the loop's cast move (Move.cast, run by the step under rulesAt): outside a main
phase the move changes nothing -/
theorem main_phase_move (R : Rules) (P : CPerm) (s : FC) (c : CS) (pl i : Nat) (o : GO)
    (hm : s.pos.step ≠ .main1 ∧ s.pos.step ≠ .main2)
    (hf : findCast c.ps.s.g pl i = some o) (hs : (rulesAt R P s).sorc o.p.name = true)
    (hfree : freeFor c.ps.s.g pl i = false) :
    (Move.cast pl i).apply (rulesAt R P s) c = c := by
  rw [Move.apply_cast, main_phase_loop R P s _ c pl i o hm hf hs hfree]
  simp [xsCast]

/-! ## 606.2 loyalty abilities -/

/-- 606.2: the loop's activation limit treats ability k as a loyalty ability exactly when its cost has
the loyalty symbol (Ab.loy): apart from a printed per-turn limit (602.5b), the once-per-turn rule of
loyalty abilities (606.3) applies iff the symbol is there -/
theorem loyalty_iff_symbol (R : Rules) (s : FC) (pl src k : Nat) (cs : List Nat) (o : GO) (ab : Ab)
    (hf : findBf s.cc.c.ps.s.g src = some o) (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab)
    (hp : ab.perTurn = none) (hs : ssOn s.cc.c.ps.s.g = false) (hw : R.actWhen o k s.pos s.cc.c.ps.s.g = true) :
    actBlocked R s (.act pl src k cs) = (ab.loy.isSome && loyUsed R s o src) := by
  simp only [actBlocked, hf, ha, hp, Bool.false_or, hs, Bool.or_false, hw, Bool.not_true]

/-- 606.2: an ability without the loyalty symbol is not a loyalty ability: activating loyalty
abilities of the same permanent this turn never limits it -/
theorem no_symbol_not_loyalty (R : Rules) (s : FC) (pl src k : Nat) (cs : List Nat) (o : GO) (ab : Ab)
    (hf : findBf s.cc.c.ps.s.g src = some o) (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab)
    (hp : ab.perTurn = none) (hl : ab.loy = none) (hs : ssOn s.cc.c.ps.s.g = false) (hw : R.actWhen o k s.pos s.cc.c.ps.s.g = true) :
    actBlocked R s (.act pl src k cs) = false := by
  rw [loyalty_iff_symbol R s pl src k cs o ab hf ha hp hs hw, hl]; rfl

/-- 606.2: activating an ability without the loyalty symbol is not activating a loyalty ability: it
does not count toward 606.3 -/
theorem no_symbol_not_counted (R : Rules) (s : FC) (o : GO) (src k : Nat) (ab : Ab)
    (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab) (hl : ab.loy = none) :
    loyUsed R { s with acts := (src, k) :: s.acts } o src = loyUsed R s o src := by
  simp [loyUsed, List.any_cons, ha, hl]

/-- 606.2: one activation of an ability WITH the symbol is a loyalty activation: afterwards the
permanent's loyalty abilities count as used this turn -/
theorem symbol_counted (R : Rules) (s : FC) (o : GO) (src k : Nat) (ab : Ab)
    (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab) (hl : ab.loy.isSome = true) :
    loyUsed R { s with acts := (src, k) :: s.acts } o src = true := by
  simp [loyUsed, List.any_cons, ha, hl]

/-- the loop step refuses an activation the limit blocks (also when the limit is 606.3) -/
theorem loop_refuses_used (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)
    (s : FC) (pl src k : Nat) (cs : List Nat) (tg : Option (List Tgt))
    (hd : s.cc.c.ps.stepDone = false) (h : actBlocked R s (.act pl src k cs) = true) :
    fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s := by
  simp [fcstep, hd, h]

/-! ## 701.16 investigate -/

/-- 701.16 / 701.16a: investigating n times creates n Clue tokens, one at a time: n new objects (ids
fresh .. fresh+n-1), each a token on the battlefield under the investigating player, one creation event
each in order, and every object that existed is still there -/
theorem investigate_n (clue : SB.Perm) (pl : Nat) : ∀ (n : Nat) (g : Game),
    ((Investigate.investigateN clue pl n).run g).fresh = g.fresh + n ∧
    ((Investigate.investigateN clue pl n).run g).evs =
      g.evs ++ (List.range n).map (fun k => Event.created (g.fresh + k)) ∧
    (∀ o ∈ g.objs, o ∈ ((Investigate.investigateN clue pl n).run g).objs) ∧
    (∀ k < n, ∃ o ∈ ((Investigate.investigateN clue pl n).run g).objs,
      o.p.id = g.fresh + k ∧ o.zone = .battlefield ∧ o.token = true ∧ o.owner = pl)
  | 0, g => ⟨rfl, by simp [Investigate.investigateN, EffI.run, runPrims], fun o h => h, fun k hk => absurd hk (by omega)⟩
  | n + 1, g => by
      have h1 := Investigate.investigate_run clue pl g
      have ih := investigate_n clue pl n ((Investigate.investigateE clue pl).run g)
      have e : (Investigate.investigateN clue pl (n + 1)).run g = (Investigate.investigateN clue pl n).run ((Investigate.investigateE clue pl).run g) := rfl
      rw [e]
      obtain ⟨o0, ho0, hz, ht, hw, hid⟩ := h1.2.2.1
      refine ⟨by rw [ih.1, h1.1]; omega, ?_, fun o ho => ih.2.2.1 o (h1.2.2.2 o ho), ?_⟩
      · rw [ih.2.1, h1.2.1, h1.1, List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc]
        congr 2; simp; intro a _; omega
      · intro k hk
        cases k with
        | zero => exact ⟨o0, ih.2.2.1 o0 ho0, by simp [hid], hz, ht, hw⟩
        | succ k =>
          obtain ⟨o, ho, hi, hz', ht', hw'⟩ := ih.2.2.2 k (by omega)
          exact ⟨o, ho, by rw [hi, h1.1]; omega, hz', ht', hw'⟩

/-! ## 701.20 reveal, 701.20e look (Game.rvl, R93 hub field) -/

/-- 701.20: the cards ids are revealed (shown to all players) -/
def revealG (ids : List Nat) (g : Game) : Game := { g with rvl := g.rvl ++ ids.map (fun i => (i, none)) }
theorem revealG_book (ids : List Nat) : BookOnly (revealG ids) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
def revealE (ids : List Nat) : EffI := .book (revealG ids) (revealG_book ids)

/-- 701.20e: player p looks at the cards ids (shown to p only) -/
def lookG (p : Nat) (ids : List Nat) (g : Game) : Game := { g with rvl := g.rvl ++ ids.map (fun i => (i, some p)) }
theorem lookG_book (p : Nat) (ids : List Nat) : BookOnly (lookG p ids) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
def lookE (p : Nat) (ids : List Nat) : EffI := .book (lookG p ids) (lookG_book p ids)

/-! ### Visibility for the duration of an effect -/

def scopeVisibility (rows : List (Nat × Option Nat)) (g : Game) : Game :=
  { g with rvl := g.rvl ++ rows }

def endVisibility (start : Nat) (rows : List (Nat × Option Nat)) (g : Game) : Game :=
  if ((g.rvl.drop start).take rows.length) == rows then
    { g with rvl := g.rvl.take start ++ g.rvl.drop (start + rows.length) }
  else g

/-- 701.20a/e: the relevant parts of a resolving effect can read the
revealed cards. When they finish, expire only the entries they added,
preserving earlier records and any reveals made by the effect itself. -/
def withVisibility (rows : List (Nat × Option Nat)) (body : EffI) : EffI :=
  .look (·.rvl.length) fun start =>
    .seq (.book (scopeVisibility rows) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
      (.seq body (.book (endVisibility start rows) (fun g => by
        unfold endVisibility
        split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))

def revealWhile (ids : List Nat) (body : EffI) : EffI :=
  withVisibility (ids.map (fun id => (id, none))) body

def lookWhile (player : Nat) (ids : List Nat) (body : EffI) : EffI :=
  withVisibility (ids.map (fun id => (id, some player))) body

theorem withVisibility_run (rows : List (Nat × Option Nat)) (body : EffI) (g : Game) :
    (withVisibility rows body).run g =
      endVisibility g.rvl.length rows (body.run (scopeVisibility rows g)) := rfl

theorem endVisibility_preserves_other (g : Game) (previous rows later : List (Nat × Option Nat))
    (layout : g.rvl = previous ++ rows ++ later) :
    (endVisibility previous.length rows g).rvl = previous ++ later := by
  have extracted : ((g.rvl.drop previous.length).take rows.length) = rows := by
    rw [layout, List.append_assoc, List.drop_left]
    simp
  have keptBefore : g.rvl.take previous.length = previous := by simp [layout, List.append_assoc]
  have keptAfter : g.rvl.drop (previous.length + rows.length) = later := by
    rw [layout]
    simpa using List.drop_left (previous ++ rows) later
  simp [endVisibility, extracted, keptBefore, keptAfter]

/-- object id has been shown to player pl (revealed to all, or looked at by pl) -/
def shownTo (g : Game) (pl id : Nat) : Bool := g.rvl.any (fun e => e.1 == id && (e.2 == none || e.2 == some pl))
/-- how many times object id was revealed or looked at -/
def reveals (g : Game) (id : Nat) : Nat := (g.rvl.filter (fun e => e.1 == id)).length

/-- 701.20: after the reveal effect resolves, each revealed card has been shown to every player -/
theorem reveal_shows (ids : List Nat) (g : Game) : ∀ id ∈ ids, ∀ pl, shownTo ((revealE ids).run g) pl id = true := by
  intro id hid pl
  have hm : (id, (none : Option Nat)) ∈ ((revealE ids).run g).rvl :=
    List.mem_append_right _ (List.mem_map.2 ⟨id, hid, rfl⟩)
  exact List.any_eq_true.2 ⟨_, hm, by simp⟩

/-- 701.20b: revealing doesn't make a card leave its zone: every object of the game, with its id and
zone, is exactly as before (no zone change, no new object, no zone-change event) -/
theorem reveal_stays (ids : List Nat) (g : Game) :
    ((revealE ids).run g).objs = g.objs ∧ ((revealE ids).run g).fresh = g.fresh ∧
      ((revealE ids).run g).evs = g.evs ∧
      (∀ o ∈ g.objs, ∃ o' ∈ ((revealE ids).run g).objs, o'.p.id = o.p.id ∧ o'.zone = o.zone) :=
  ⟨rfl, rfl, rfl, fun o ho => ⟨o, ho, rfl, rfl⟩⟩

/-- 701.20c: a card that is currently revealed may be revealed again: the effect is not refused or
absorbed, it is one more reveal of that card (and the card stays shown) -/
theorem reveal_again (id pl : Nat) (g : Game) (_hr : shownTo g pl id = true) :
    shownTo ((revealE [id]).run g) pl id = true ∧ reveals ((revealE [id]).run g) id = reveals g id + 1 := by
  refine ⟨reveal_shows [id] g id (by simp) pl, ?_⟩
  simp [reveals, revealE, EffI.run, revealG, List.filter_append]

/-- 701.20e: looking at a card shows it to the specified player -/
theorem look_shows (p : Nat) (ids : List Nat) (g : Game) : ∀ id ∈ ids, shownTo ((lookE p ids).run g) p id = true := by
  intro id hid
  have hm : (id, some p) ∈ ((lookE p ids).run g).rvl := List.mem_append_right _ (List.mem_map.2 ⟨id, hid, rfl⟩)
  exact List.any_eq_true.2 ⟨_, hm, by simp⟩

/-- 701.20e: ... and only to that player: what every other player has been shown is unchanged -/
theorem look_only (p q : Nat) (ids : List Nat) (g : Game) (hq : q ≠ p) (id : Nat) :
    shownTo ((lookE p ids).run g) q id = shownTo g q id := by
  have h : (ids.map (fun i => (i, some p))).any (fun e => e.1 == id && (e.2 == none || e.2 == some q)) = false := by
    rw [List.any_eq_false]; intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    have : (some p == some q) = false := by simp; exact Ne.symm hq
    simp [this]
  simp only [shownTo, lookE, EffI.run, lookG, List.any_append, h, Bool.or_false]

/-- 701.20e: looking follows the rules of revealing: the card does not leave its zone (701.20b) and a
card can be looked at again (701.20c) -/
theorem look_same_rules (p id : Nat) (g : Game) :
    ((lookE p [id]).run g).objs = g.objs ∧ ((lookE p [id]).run g).fresh = g.fresh ∧
      ((lookE p [id]).run g).evs = g.evs ∧ reveals ((lookE p [id]).run g) id = reveals g id + 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [reveals, lookE, EffI.run, lookG, List.filter_append]

end CR.CovR93

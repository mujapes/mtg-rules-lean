import CR.KwSneak
import CR.CounterLoop
import CR.GameMain
/-!
# R54 (GAPS 340): resolving-permanent-spell entry hooks ON THE LOOP

The loop resolves through lstep -> gstep -> gpass -> resolveTop -> effT -> effF -> leaveStack ->
moveStackObj; moveStackObj applies Game.entH (through entS: only tapped/loyalty/ctrs of the new
permanent) and appends Game.entJ's 508.4 rows (entJA). Card data installs these Game fields at game
start, like entT/entP1. Here: sneak 702.190b, compleated 702.150a, impending 702.176a as such data,
and leaf theorems about moveStackObj itself.
-/
namespace CR.KwEntHook
open CR CR.Gm CR.GameValidStack CR.CounterLoop

/-! ## data (the hook reads only Game.altp, Game.phyl, Game.ext and the stack object) -/

/-- 702.190b: sneak paid for spell i (name nm), in the components Game.altp/Game.ext -/
def sneakPaidV (altp : List (Nat × Nat)) (ext : Nat → List (List Int)) (i nm : Nat) : Bool :=
  match altp.lookup i with
  | none => false
  | some j => (ext KwSneak.sneakCardTag).any (fun r => r.take 2 == [(nm : Int), (j : Int)])

theorem sneakPaidV_eq (g : Game) (i nm : Nat) : sneakPaidV g.altp g.ext i nm = KwSneak.sneakPaid g i nm := rfl

/-- the recorded defender for spell i (ext 23) -/
def sneakTgtV (ext : Nat → List (List Int)) (i : Nat) : Option (Nat × Nat) :=
  match (ext KwSneak.sneakTgtTag).find? (fun r => r.head? == some (i : Int)) with
  | none => none
  | some r => some ((r.getD 1 0).toNat, (r.getD 2 0).toNat)

theorem sneakTgtV_eq (g : Game) (i : Nat) : sneakTgtV g.ext i = KwSneak.sneakTgt g i := rfl

/-- 702.190b: enters tapped (when sneak was paid and the defender recorded) -/
def sneakH (altp _phyl : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : SB.Perm) : SB.Perm :=
  if sneakPaidV altp ext o.p.id o.p.name && (sneakTgtV ext o.p.id).isSome then { p with tapped := true } else p

/-- 702.190b/508.4: and attacking the recorded defender (ext 23 rows exist only for sneak casts) -/
def sneakJ (ext : Nat → List (List Int)) (o : GO) : Option (Nat × Nat) := sneakTgtV ext o.p.id

/-- 702.150a/107.4f: two fewer loyalty per Phyrexian symbol paid with life (Game.phyl row) -/
def compH (_altp phyl : List (Nat × Nat)) (_ext : Nat → List (List Int)) (o : GO) (p : SB.Perm) : SB.Perm :=
  match phyl.find? (·.1 == o.p.id) with
  | none => p
  | some e => { p with loyalty := p.loyalty - 2 * e.2 }

/-- 702.176a: impending N paid (altp index matches a card row [name, idx, N] in ext 21) -/
def impNV (altp : List (Nat × Nat)) (ext : Nat → List (List Int)) (i nm : Nat) : Nat :=
  match altp.lookup i with
  | none => 0
  | some j => match (ext impCardTag).find? (fun r => r.take 2 == [(nm : Int), (j : Int)]) with
    | none => 0
    | some r => (r.getD 2 0).toNat

theorem impNV_eq (g : Game) (i nm : Nat) : impNV g.altp g.ext i nm = impN g i nm := rfl

/-- 702.176a/122.6: enters with N time counters (kind 4) -/
def impH (altp _phyl : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : SB.Perm) : SB.Perm :=
  { p with ctrs := p.ctrs ++ List.replicate (impNV altp ext o.p.id o.p.name) 4 }

/-- all three, as one installed hook (each touches its own field; sneak only tapped) -/
def allH (a ph : List (Nat × Nat)) (e : Nat → List (List Int)) (o : GO) (p : SB.Perm) : SB.Perm :=
  impH a ph e o (compH a ph e o (sneakH a ph e o p))

/-! ## the loop's own step: moveStackObj (reached from leaveStack/effF/resolveTop) -/

/-- the permanent a resolving spell o becomes (the object moveStackObj appends) -/
def newP (g : Game) (o : GO) : SB.Perm :=
  entS g o .battlefield (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn)

theorem resolve_obj (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p = newP g o :=
  ⟨_, moveStack_obj g t .battlefield o hf, rfl, rfl⟩

theorem resolve_join (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    (moveStackObj g t .battlefield).joinAtk = g.joinAtk ++ entJA g o .battlefield g.fresh := by
  simp [moveStackObj, hf]

/-- (1) THEOREM 702.190b on the loop: sneak paid + defender recorded => the new permanent enters tapped
and a 508.4 row (new id, defender) is added -/
theorem sneak_loop (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hH : g.entH = sneakH) (hJ : g.entJ = sneakJ)
    (hp : KwSneak.sneakPaid g o.p.id o.p.name = true) (k n : Nat) (ht : KwSneak.sneakTgt g o.p.id = some (k, n)) :
    (∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g.fresh ∧ x.p.tapped = true) ∧
    (g.fresh, k, n) ∈ (moveStackObj g t .battlefield).joinAtk := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hz, hxp⟩ := resolve_obj g t o hf
    refine ⟨x, hx, hz, by rw [hxp, newP, entS_id, entO_id]; rfl, ?_⟩
    rw [hxp]; simp only [newP, entS, ↓reduceIte, hH, sneakH]
    rw [sneakPaidV_eq, sneakTgtV_eq]
    simp [SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF, hp, ht]
  · rw [resolve_join g t o hf]; simp [entJA, hJ, sneakJ, sneakTgtV_eq, ht]

/-- (1) cast normally (no sneak paid, no defender record): neither tapped by the hook nor attacking -/
theorem sneak_loop_normal (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hH : g.entH = sneakH) (hJ : g.entJ = sneakJ) (ht : KwSneak.sneakTgt g o.p.id = none) :
    newP g o = entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn ∧
    (moveStackObj g t .battlefield).joinAtk = g.joinAtk := by
  refine ⟨?_, ?_⟩
  · simp only [newP, entS, ↓reduceIte, hH, sneakH]
    rw [sneakTgtV_eq, ht]; simp
  · rw [resolve_join g t o hf]; simp [entJA, hJ, sneakJ, sneakTgtV_eq, ht]

/-- (2) THEOREM 702.150a on the loop: compleated loyalty = loyalty before the hook - 2 per symbol paid with life -/
theorem comp_loop (g : Game) (o : GO) (hH : g.entH = compH) (e : Nat × Nat)
    (he : g.phyl.find? (·.1 == o.p.id) = some e) :
    (newP g o).loyalty =
      (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn).loyalty - 2 * e.2 := by
  simp only [newP, entS, ↓reduceIte, hH, compH, he]

/-- (3) THEOREM 702.176a on the loop: impending N paid => enters with N more time counters (kind 4) -/
theorem imp_loop (g : Game) (o : GO) (hH : g.entH = impH) :
    (newP g o).ctrs =
      (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn).ctrs
        ++ List.replicate (impN g o.p.id o.p.name) 4 := by
  simp only [newP, entS, ↓reduceIte, hH, impH, impNV_eq]

/-- no hook installed: the loop's entry is exactly the pre-R54 one -/
theorem newP_default (g : Game) (o : GO) (hH : g.entH = fun _ _ _ _ p => p) :
    newP g o = entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn := by
  simp [newP, hH]

end CR.KwEntHook

/-! ## R55: the game-start installer (card data in Game, like entT/teffs) and the headline on it -/
namespace CR.KwEntHook
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CounterLoop CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- install the three entry hooks: entH := allH, entJ := sneakJ (nothing else changes) -/
def inst (g : Game) : Game := { g with entH := allH, entJ := sneakJ }

/-- the installer on a whole loop state (FC) -/
def instFC (s : FC) : FC :=
  { s with cc := { s.cc with c := { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := inst s.cc.c.ps.s.g } } } } }

private theorem plView_congr {g g' : Game} (h1 : g'.pls = g.pls) (h2 : g'.team = g.team) (h3 : g'.tshare = g.tshare) (h4 : g'.emp = g.emp) :
    plView g' = plView g := Gm.plView_congr4 h1 h2 h3 h4
theorem sh_ent (g : Game) (h j) : shieldAtt { g with entH := h, entJ := j } = shieldAtt g := rfl
theorem shP_ent (g : Game) (h j) : shieldPlAtt { g with entH := h, entJ := j } = shieldPlAtt g := rfl

theorem inst_rows (g : Game) : ReplGame.rows (inst g) = ReplGame.rows g := by
  have h1 : (inst g).ext = g.ext := rfl
  have h2 : (inst g).objs = g.objs := rfl
  have h3 : (inst g).cleanups = g.cleanups := rfl
  have ha : ReplGame.alive (inst g) = ReplGame.alive g := by funext r; unfold ReplGame.alive lsOnBf lsLive; simp only [h2, h3]
  unfold ReplGame.rows ReplGame.stored ReplGame.derived ReplGame.regRow ReplGame.rowRep ReplGame.alive
    ReplGame.noPrev ReplGame.redirOK lsOnBf lsLive dmgAt
  simp only [h1, h2, h3, ha]

theorem inst_pick (g : Game) : ReplGame.pickG (inst g) = ReplGame.pickG g := by
  have h2 : (inst g).objs = g.objs := rfl
  have h4 : (inst g).picks = g.picks := rfl
  have h5 : (inst g).evs = g.evs := rfl
  funext cs e; unfold ReplGame.pickG ReplGame.who; simp only [h2, h4, h5]

theorem inst_bf (g : Game) : bfView (inst g) = bfView g := by
  have h0 : bfView0 (inst g) = bfView0 g := by
    unfold bfView0; rw [plView_congr (g := g) (g' := inst g) rfl rfl rfl rfl]
    rw [show inst g = { g with entH := allH, entJ := sneakJ } from rfl, sh_ent, shP_ent]; rfl
  have hr : ∀ e, ReplGame.replG (inst g) e = ReplGame.replG g e := fun e => by
    unfold ReplGame.replG; rw [inst_rows, inst_pick]
  have ht : ∀ e, ReplGame.traceG (inst g) e = ReplGame.traceG g e := fun e => by
    unfold ReplGame.traceG; rw [inst_rows, inst_pick]
  have h2 : (inst g).objs = g.objs := rfl
  have hd : doutOf (inst g) = doutOf g := by
    funext i; unfold doutOf outCode sbaE; rw [h0]; simp only [hr, ht, h2]
  unfold bfView; rw [plView_congr (g := g) (g' := inst g) rfl rfl rfl rfl, hd]
  simp only [hr]
  rw [show inst g = { g with entH := allH, entJ := sneakJ } from rfl, sh_ent, shP_ent]; rfl
theorem inst_applies (g : Game) : applies (inst g) = applies g := by
  have h1 : (inst g).objs = g.objs := rfl
  simp only [applies, inst_bf, h1]

theorem instFC_g (s : FC) : (instFC s).cc.c.ps.s.g = inst s.cc.c.ps.s.g := rfl

/-- installing keeps a fresh game fresh (Fresh never reads entH/entJ) -/
theorem inst_fresh (n : Nat) (s : FC) (h : Fresh n s) : Fresh n (instFC s) :=
  ⟨h.ids, h.fresh, h.stack, h.pend, h.tokens, h.zones, h.outz, h.atk, h.blk, h.prio,
    (by rw [instFC_g, inst_applies]; exact h.sba), h.seats⟩

/-- THEOREM: the headline validity theorem holds for every game started with the hooks installed -/
theorem inst_no_invalid (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is (instFC s)) :=
  no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a (instFC s) (inst_fresh _ s hs) is

/-- the base permanent before the hook -/
abbrev baseP (g : Game) (o : GO) : SB.Perm :=
  entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn

/-- with allH installed: sneak paid + defender recorded => tapped (compH/impH keep tapped) -/
theorem all_tapped (g : Game) (o : GO) (hH : g.entH = allH)
    (hp : KwSneak.sneakPaid g o.p.id o.p.name = true) (k n : Nat) (ht : KwSneak.sneakTgt g o.p.id = some (k, n)) :
    (newP g o).tapped = true := by
  simp only [newP, entS, ↓reduceIte, hH, allH, impH, compH, sneakH]
  rw [sneakPaidV_eq, sneakTgtV_eq]
  split <;> simp [hp, ht]

/-- with allH installed: loyalty = base - 2 per Phyrexian symbol paid with life (sneakH/impH keep loyalty) -/
theorem all_loyalty (g : Game) (o : GO) (hH : g.entH = allH) (e : Nat × Nat)
    (he : g.phyl.find? (·.1 == o.p.id) = some e) :
    (newP g o).loyalty = (baseP g o).loyalty - 2 * e.2 := by
  simp only [newP, entS, ↓reduceIte, hH, allH, impH, compH, he, sneakH]
  split <;> rfl

/-- with allH installed: N time counters added (sneakH/compH keep ctrs) -/
theorem all_ctrs (g : Game) (o : GO) (hH : g.entH = allH) :
    (newP g o).ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 := by
  simp only [newP, entS, ↓reduceIte, hH, allH, impH, compH, sneakH, impNV_eq]
  split <;> split <;> rfl

/-- THEOREM (installed game, the loop's resolution step moveStackObj): all three at once -/
theorem inst_resolve (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (moveStackObj (inst g) t .battlefield).objs, x.zone = .battlefield ∧ x.p = newP (inst g) o ∧
      (KwSneak.sneakPaid (inst g) o.p.id o.p.name = true → ∀ k n, KwSneak.sneakTgt (inst g) o.p.id = some (k, n) →
        x.p.tapped = true ∧ ((inst g).fresh, k, n) ∈ (moveStackObj (inst g) t .battlefield).joinAtk) ∧
      (∀ e, (inst g).phyl.find? (·.1 == o.p.id) = some e → x.p.loyalty = (baseP (inst g) o).loyalty - 2 * e.2) ∧
      x.p.ctrs = (baseP (inst g) o).ctrs ++ List.replicate (impN (inst g) o.p.id o.p.name) 4 := by
  obtain ⟨x, hx, hz, hxp⟩ := resolve_obj (inst g) t o hf
  refine ⟨x, hx, hz, hxp, fun hp k n ht => ⟨?_, ?_⟩, fun e he => ?_, ?_⟩
  · rw [hxp]; exact all_tapped _ o rfl hp k n ht
  · have ht2 : KwSneak.sneakTgt g o.p.id = some (k, n) := ht
    rw [resolve_join (inst g) t o hf]; simp [entJA, inst, sneakJ, sneakTgtV_eq, ht2]
  · rw [hxp]; exact all_loyalty _ o rfl e he
  · rw [hxp]; exact all_ctrs _ o rfl


/-! ## R57 (GAPS 340 (b)): the defender record written on the loop at cast. fcstep's castC branch
marks the cast with `snkR s R`: Rules.castExt plus, for each attacking creature the cast returns
(Rules.xret), the Game.ext 23 row [spell id, kind, target] with its defender from the combat record
of the state before the cast; castMark writes it only when the cast goes through -/

/-- the kind/target encoding of the row decodes (joinTgt) back to the recorded defender -/
theorem snkRow_tgt (dfd : Nat → ATgt) (sp a : Nat) :
    joinTgt (((snkRow dfd sp a).getD 1 0).toNat, ((snkRow dfd sp a).getD 2 0).toNat) = dfd a := by
  unfold snkRow; split <;> simp_all [joinTgt]

/-- returning no attacking creature (a normal cast, or a returned creature not attacking): the cast's
rows are exactly the card data's -/
theorem snk_none (s : FC) (R : Rules) (sp : Nat)
    (h : (R.xret s.cc.c.ps.s.g sp).filter s.cc.atk.contains = []) (nm alt) :
    (snkR s R).castExt nm alt sp = R.castExt nm alt sp := by
  simp [snkR, snkRows, h]

/-- THEOREM 702.190b (record): returning attacking creature a for spell sp adds exactly the row whose
decoding is a's defender before the cast, tagged 23 (the tag sneak's resolution reads) -/
theorem snk_record (s : FC) (R : Rules) (sp a : Nat)
    (ha : (R.xret s.cc.c.ps.s.g sp).filter s.cc.atk.contains = [a]) (nm alt) :
    (snkR s R).castExt nm alt sp = R.castExt nm alt sp ++ [(KwSneak.sneakTgtTag, snkRow s.cc.dfd sp a)] ∧
      (snkRow s.cc.dfd sp a).head? = some (sp : Int) ∧
      joinTgt (((snkRow s.cc.dfd sp a).getD 1 0).toNat, ((snkRow s.cc.dfd sp a).getD 2 0).toNat) = s.cc.dfd a := by
  refine ⟨by simp [snkR, snkRows, ha, KwSneak.sneakTgtTag], ?_, snkRow_tgt _ _ _⟩
  unfold snkRow; split <;> rfl

/-- the row, once in Game.ext 23 ahead of any other row for sp, is what sneakTgt reads -/
theorem snk_read (g : Game) (dfd : Nat → ATgt) (sp a : Nat) (pre : List (List Int))
    (hpre : pre.find? (fun r => r.head? == some (sp : Int)) = none)
    (he : ∃ post, g.ext KwSneak.sneakTgtTag = pre ++ snkRow dfd sp a :: post) :
    ∃ k n, KwSneak.sneakTgt g sp = some (k, n) ∧ joinTgt (k, n) = dfd a := by
  obtain ⟨post, he⟩ := he
  refine ⟨_, _, ?_, snkRow_tgt dfd sp a⟩
  simp only [KwSneak.sneakTgt, he, List.find?_append, hpre, Option.none_or]
  rw [List.find?_cons_of_pos]; unfold snkRow; split <;> simp

/-- THEOREM 702.190b + 508.4 end to end: when that spell resolves (hooks installed, sneak paid) with the
row read, the permanent enters tapped and a 508.4 row attacking a's defender is added -/
theorem snk_enters_attacking (g : Game) (t : Nat) (o : GO) (dfd : Nat → ATgt) (a k n : Nat)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hH : g.entH = sneakH) (hJ : g.entJ = sneakJ) (hp : KwSneak.sneakPaid g o.p.id o.p.name = true)
    (ht : KwSneak.sneakTgt g o.p.id = some (k, n)) (hd : joinTgt (k, n) = dfd a) :
    (∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g.fresh ∧ x.p.tapped = true) ∧
    ∃ e ∈ (moveStackObj g t .battlefield).joinAtk, e.1 = g.fresh ∧ joinTgt e.2 = dfd a :=
  have l := sneak_loop g t o hf hH hJ hp k n ht
  ⟨l.1, _, l.2, rfl, hd⟩
end CR.KwEntHook

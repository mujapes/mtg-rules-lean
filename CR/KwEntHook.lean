import CR.KwSneak
import CR.CounterLoop
import CR.GameMain
/-!
# R54 (GAPS 340): resolving-permanent-spell entry rules ON THE LOOP

The loop resolves through lstep -> gstep -> gpassPrepared -> resolveTopPrepared -> effT -> effF -> leaveStack ->
moveStackObj; moveStackObj applies Game.entH (through entS: tapped/loyalty/ctrs/lore of the new
permanent) and appends Game.entJ's 508.4 rows (entJA).
R9 (core item 2, A): entH / entJ are no longer Game fields that card data "installs": they are the fixed
rule code Gm.EntR.allH (sneak 702.190b, compleated 702.150a, impending 702.176a, vanishing, graft, unleash,
fading, Saga, escapes-with) and the sneak defender row. Every theorem below holds for EVERY game; the only
hypotheses are on the game's data (what was paid, which rows exist).
-/
namespace CR.KwEntHook
open CR CR.Gm CR.GameValidStack CR.CounterLoop

/-! ## data (the rules read only Game.altp, Game.phyl, Game.ext and the stack object) -/

abbrev sneakPaidV := EntR.sneakPaidV
abbrev sneakTgtV := EntR.sneakTgtV
abbrev sneakH := EntR.sneakH
abbrev compH := EntR.compH
abbrev impNV := EntR.impNV
abbrev impH := EntR.impH
abbrev allH := EntR.allH
/-- 702.190b/508.4: the defender row of the sneak cast -/
def sneakJ (ext : Nat → List (List Int)) (o : GO) : Option (Nat × Nat) := EntR.sneakTgtV ext o.p.id

theorem sneakPaidV_eq (g : Game) (i nm : Nat) : EntR.sneakPaidV g.altp g.ext i nm = KwSneak.sneakPaid g i nm := rfl
theorem sneakTgtV_eq (g : Game) (i : Nat) : EntR.sneakTgtV g.ext i = KwSneak.sneakTgt g i := rfl
theorem impNV_eq (g : Game) (i nm : Nat) : EntR.impNV g.altp g.ext i nm = impN g i nm := rfl

/-- the entry rules ARE the game's (no installing) -/
theorem entH_eq (g : Game) : g.entH = EntR.allH := rfl
theorem entJ_eq (g : Game) : g.entJ = sneakJ := rfl

/-! ## the loop's own step: moveStackObj (reached from leaveStack/effF/resolveTopPrepared) -/

/-- the permanent a resolving spell o becomes (the object moveStackObj appends) -/
def newP (g : Game) (o : GO) : SB.Perm :=
  entS g o .battlefield (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn)

/-- the base permanent before the entry rules -/
abbrev baseP (g : Game) (o : GO) : SB.Perm :=
  entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn

theorem resolve_obj (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p = entCopyZ g o .battlefield (newP g o) :=
  ⟨_, moveStack_obj g t .battlefield o hf, rfl, rfl⟩

theorem resolve_join (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    (moveStackObj g t .battlefield).joinAtk = g.joinAtk ++ entJA g o .battlefield g.fresh := by
  simp [moveStackObj, hf, StickerClock.renewSelected]

/-- the four fields the entry step takes from the rules, exactly -/
theorem newP_tapped (g : Game) (o : GO) :
    (newP g o).tapped = ((baseP g o).tapped || (EntR.sneakH g.altp g.phyl g.ext o (baseP g o)).tapped) := by
  simp only [newP, entS, ↓reduceIte, Game.entH, EntR.allH_tapped]
theorem newP_loyalty (g : Game) (o : GO) :
    (newP g o).loyalty = (EntR.compH g.altp g.phyl g.ext o (baseP g o)).loyalty := by
  simp only [newP, entS, ↓reduceIte, Game.entH, EntR.allH_loyalty]
theorem newP_ctrs (g : Game) (o : GO) (up : faceDownEntry g o = false) :
    (newP g o).ctrs = (baseP g o).ctrs ++ EntR.addC g.altp g.phyl g.ext o (baseP g o).kwp := by
  exact entS_ctrs _ _ _ up
theorem newP_lore (g : Game) (o : GO) (up : faceDownEntry g o = false) :
    (newP g o).lore = (baseP g o).lore + EntR.loreAdd g.ext o (baseP g o).kwp := by
  exact entS_lore _ _ _ up

/-- (1) THEOREM 702.190b on the loop: sneak paid + defender recorded => the new permanent enters tapped
and a 508.4 row (new id, defender) is added -/
theorem sneak_loop (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hp : KwSneak.sneakPaid g o.p.id o.p.name = true) (k n : Nat) (ht : KwSneak.sneakTgt g o.p.id = some (k, n)) :
    (∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g.fresh ∧ x.p.tapped = true) ∧
    (g.fresh, k, n) ∈ (moveStackObj g t .battlefield).joinAtk := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hz, hxp⟩ := resolve_obj g t o hf
    refine ⟨x, hx, hz, by rw [hxp, entCopyZ_id, newP, entS_id, entO_id]; rfl, ?_⟩
    rw [hxp, entCopyZ_tapped, newP_tapped, EntR.sneakH_eq, sneakPaidV_eq, sneakTgtV_eq]
    simp [hp, ht]
  · rw [resolve_join g t o hf]; simp [entJA, Game.entJ, sneakTgtV_eq, ht]

/-- (1) cast normally (no defender record): not tapped by the rule, not attacking -/
theorem sneak_loop_normal (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (ht : KwSneak.sneakTgt g o.p.id = none) :
    (newP g o).tapped = (baseP g o).tapped ∧ (moveStackObj g t .battlefield).joinAtk = g.joinAtk := by
  refine ⟨?_, ?_⟩
  · rw [newP_tapped, EntR.sneakH_eq, sneakTgtV_eq, ht]; simp
  · rw [resolve_join g t o hf]; simp [entJA, Game.entJ, sneakTgtV_eq, ht]

/-- (2) THEOREM 702.150a on the loop: compleated loyalty = loyalty before the rule - 2 per symbol paid with life -/
theorem comp_loop (g : Game) (o : GO) (e : Nat × Nat)
    (he : g.phyl.find? (·.1 == o.p.id) = some e) :
    (newP g o).loyalty = (baseP g o).loyalty - 2 * e.2 := by
  rw [newP_loyalty]; simp only [EntR.compH, he]

/-- (3) THEOREM 702.176a on the loop: impending N paid => the N time counters (kind 4) are the first
counters the entry rules add -/
theorem imp_loop (g : Game) (o : GO) (up : faceDownEntry g o = false) :
    ∃ rest, (newP g o).ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 ++ rest := by
  rw [newP_ctrs _ _ up]; exact ⟨_, by simp only [EntR.addC, impNV_eq, List.append_assoc]; rfl⟩


/-! ## R9: exact companions of the block statements: when no other entry rule adds counters, the entry
counters are exactly that rule's N -/
/-- the fade counters of the fading rule (702.32a) -/
def fadeC (kwp : List (Nat × Nat)) : List Nat := (kwp.filter (fun v => v.1 == 205)).flatMap (fun v => List.replicate v.2 40)

section exact
variable (g : Game) (o : GO)
set_option quotPrecheck false in
local notation "I" => EntR.impNV g.altp g.ext o.p.id o.p.name
set_option quotPrecheck false in
local notation "V" => EntR.nOf g.ext 71 o.p.name
set_option quotPrecheck false in
local notation "Gr" => EntR.nOf g.ext 72 o.p.name
set_option quotPrecheck false in
local notation "U" => EntR.nOf g.ext 73 o.p.id
set_option quotPrecheck false in
local notation "F" => fadeC (baseP g o).kwp
set_option quotPrecheck false in
local notation "E" => EntR.escC g.altp g.ext o

/-- 702.176a exact -/
theorem imp_exact (up : faceDownEntry g o = false) (h2 : V = 0) (h3 : Gr = 0) (h4 : U = 0) (h5 : F = []) (h6 : E = []) (sun : EntR.sunCharge g.ext o = []) :
    (newP g o).ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 := by
  rw [newP_ctrs _ _ up]; (try unfold fadeC at h5); simp only [EntR.addC, sun, h2, h3, h4, h5, h6, impNV_eq]; simp
/-- 702.63a exact -/
theorem van_exact (up : faceDownEntry g o = false) (h1 : I = 0) (h3 : Gr = 0) (h4 : U = 0) (h5 : F = []) (h6 : E = []) (sun : EntR.sunCharge g.ext o = []) :
    (newP g o).ctrs = (baseP g o).ctrs ++ List.replicate V 4 := by
  rw [newP_ctrs _ _ up]; (try unfold fadeC at h5); simp only [EntR.addC, sun, h1, h3, h4, h5, h6]; simp
/-- 702.58a exact -/
theorem graft_exact (up : faceDownEntry g o = false) (h1 : I = 0) (h2 : V = 0) (h4 : U = 0) (h5 : F = []) (h6 : E = []) (sun : EntR.sunCharge g.ext o = []) :
    (newP g o).ctrs = (baseP g o).ctrs ++ List.replicate Gr 0 := by
  rw [newP_ctrs _ _ up]; (try unfold fadeC at h5); simp only [EntR.addC, sun, h1, h2, h4, h5, h6]; simp
/-- 702.98a exact -/
theorem unl_exact (up : faceDownEntry g o = false) (h1 : I = 0) (h2 : V = 0) (h3 : Gr = 0) (h5 : F = []) (h6 : E = []) (sun : EntR.sunCharge g.ext o = []) :
    (newP g o).ctrs = (baseP g o).ctrs ++ List.replicate U 0 := by
  rw [newP_ctrs _ _ up]; (try unfold fadeC at h5); simp only [EntR.addC, sun, h1, h2, h3, h5, h6]; simp
/-- 702.32a exact -/
theorem fade_exact (up : faceDownEntry g o = false) (h1 : I = 0) (h2 : V = 0) (h3 : Gr = 0) (h4 : U = 0) (h6 : E = []) (sun : EntR.sunCharge g.ext o = []) :
    (newP g o).ctrs = (baseP g o).ctrs ++ F := by
  rw [newP_ctrs _ _ up]; (try unfold fadeC at h5); simp only [EntR.addC, sun, h1, h2, h3, h4, h6]; simp [fadeC]
end exact
end CR.KwEntHook

/-! ## R55 -> R9: nothing to install any more -/
namespace CR.KwEntHook
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CounterLoop CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- R9: the entry rules are rule code; the former installer is the identity -/
def inst (g : Game) : Game := g
def instFC (s : FC) : FC := s
theorem instFC_g (s : FC) : (instFC s).cc.c.ps.s.g = inst s.cc.c.ps.s.g := rfl
theorem inst_fresh (n : Nat) (s : FC) (h : Fresh n s) : Fresh n (instFC s) := h

/-- THEOREM (the loop's resolution step moveStackObj, every game): all three at once -/
theorem inst_resolve (g : Game) (t : Nat) (o : GO)
    (up : faceDownEntry g o = false)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p = entCopyZ g o .battlefield (newP g o) ∧
      (KwSneak.sneakPaid g o.p.id o.p.name = true → ∀ k n, KwSneak.sneakTgt g o.p.id = some (k, n) →
        x.p.tapped = true ∧ (g.fresh, k, n) ∈ (moveStackObj g t .battlefield).joinAtk) ∧
      (g.entCp o = 0 → ∀ e, g.phyl.find? (·.1 == o.p.id) = some e → x.p.loyalty = (baseP g o).loyalty - 2 * e.2) ∧
      ∃ rest, x.p.ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 ++ rest := by
  obtain ⟨x, hx, hz, hxp⟩ := resolve_obj g t o hf
  refine ⟨x, hx, hz, hxp, fun hp k n ht => ?_, fun hcp e he => ?_, ?_⟩
  · obtain ⟨⟨y, hy, _, hyi, hyt⟩, hj⟩ := sneak_loop g t o hf hp k n ht
    refine ⟨?_, hj⟩; rw [hxp, entCopyZ_tapped, newP_tapped, EntR.sneakH_eq, sneakPaidV_eq, sneakTgtV_eq]; simp [hp, ht]
  · rw [hxp, entCopyZ_none _ _ _ _ hcp]; exact comp_loop g o e he
  · rw [hxp, entCopyZ_ctrs]; exact imp_loop g o up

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
    (hp : KwSneak.sneakPaid g o.p.id o.p.name = true)
    (ht : KwSneak.sneakTgt g o.p.id = some (k, n)) (hd : joinTgt (k, n) = dfd a) :
    (∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g.fresh ∧ x.p.tapped = true) ∧
    ∃ e ∈ (moveStackObj g t .battlefield).joinAtk, e.1 = g.fresh ∧ joinTgt e.2 = dfd a :=
  have l := sneak_loop g t o hf hp k n ht
  ⟨l.1, _, l.2, rfl, hd⟩
end CR.KwEntHook

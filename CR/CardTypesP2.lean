import CR.GameMain
import CR.PTLayered
import CR.CastGate
import CR.CardTypesP1
-- part 2 of CR.CardTypes (lines 221-436 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.CardTypes
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- THEOREM (301.7b): with no P/T effects at all, a creature Vehicle has exactly its printed P/T
(no P/T effects, no plus-one or minus-one counters; power below 0 counts as 0) -/
theorem vehicle_printed_plain (base sab) (g : Game) (o : GO) (h : o.p.isCreature = true)
    (hs : ∀ L V, PTLayered.effsAt sab [] L V = []) (hp : o.p.plus = 0) (hm : o.p.minus = 0) :
    ptVeh base sab [] g o = ((base o.p.id).1.toNat, (base o.p.id).2) := by
  simp [ptVeh, h, PTLayered.ptL, PTLayered.rStaged, PTLayered.stage, hs, PTLayered.ctrAdd, PTLayered.eraseO, hp, hm, chars, order, List.mergeSort]

/-! ## 307.5a "any time a sorcery couldn't have been cast"

The check reads only the caster and the state the spell was cast in: the caster had priority,
it was a main phase of their turn and the stack was empty (307.5). `sorceryTime` is that
condition on a loop state; the 307.5a check is its negation. Sorcery-speed casting in the
casting loop (CastGate.rulesAt, real phase) is accepted only at sorcery time, so no sorcery-speed
spell without a flash permission ever satisfies the 307.5a check.
-/

/-- 307.5: player pl could cast a sorcery in loop state s now -/
def sorceryTime (s : FC) (pl : Nat) : Bool :=
  seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl && CastGate.isMainStep s && seatAllowed s.cc.c.ps.s.g s.cc.c.ps.active pl && s.cc.c.ps.s.stack.isEmpty

/-- 307.5a: "cast any time a sorcery couldn't have been cast" -/
def castAtNonSorceryTime (s : FC) (pl : Nat) : Bool := !sorceryTime s pl

/-- THEOREM (307.5a): the check is true exactly when the caster lacked priority, or it was not
a main phase, or not the caster's turn, or the stack was non-empty -/
theorem nonSorcery_iff (s : FC) (pl : Nat) :
    castAtNonSorceryTime s pl = true ↔
      (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl = false ∨ CastGate.isMainStep s = false ∨ seatAllowed s.cc.c.ps.s.g s.cc.c.ps.active pl = false ∨ s.cc.c.ps.s.stack ≠ []) := by
  unfold castAtNonSorceryTime sorceryTime
  cases h1 : (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl) <;> cases h2 : CastGate.isMainStep s <;>
    cases h3 : (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.active pl) <;> cases h4 : s.cc.c.ps.s.stack.isEmpty <;>
    simp_all [List.isEmpty_iff]

/-- THEOREM (307.5a + 307.1, in the casting loop): a sorcery-speed spell with no flash
permission that the loop lets the priority holder cast was cast at sorcery time, so the 307.5a
check is false for it -/
theorem sorcery_cast_not_nonSorcery (R : Rules) (P : CastGate.CPerm) (s : FC) (n : Nat)
    (hs : R.sorc n = true) (hf : P.flash s s.cc.c.ps.holder n = false)
    (h : mayCast ((CastGate.rulesAt R P s).sorc n) (CastGate.rulesAt R P s).main
      (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.active s.cc.c.ps.holder) s.cc.c.ps.s.stack.isEmpty = true) :
    castAtNonSorceryTime s s.cc.c.ps.holder = false := by
  obtain ⟨hm, ho, he⟩ := CastGate.sorcery_timing R P s n _ _ hs hf h
  have hm' : CastGate.isMainStep s = true := by
    unfold CastGate.isMainStep; rcases hm with hm | hm <;> simp [hm]
  simp [castAtNonSorceryTime, sorceryTime, hm', ho, he]

/-! ## 608.3/302.6/110.2: a resolving permanent spell enters summoning-sick under its controller -/

/-- R9: the copy record keeps the summoning-sickness status flag (kwWear keeps status flags) -/
theorem entCopyZ_sick (g : Game) (o : GO) (z : Zone) (p : SB.Perm) :
    (entCopyZ g o z p).has SB.Flag.sick = p.has SB.Flag.sick := by
  have hs : statM.testBit SB.Flag.sick = true := by decide
  unfold entCopyZ entCopy; split
  · split
    · rfl
    · split
      · simp only [SB.Perm.has, wear]; rw [kwWear_testBit, hs]; rfl
      · rfl
  · rfl

/-- THEOREM (302.6, 110.2, GAPS 247 for the resolution path): the permanent a resolving spell
becomes has the summoning-sickness flag, and its controller is the spell's controller -/
theorem resolve_sick_ctrl (g : Game) (t : Nat) (y : GO) (hy : y ∈ (moveStackObj g t .battlefield).objs)
    (hi : y.p.id = g.fresh) (hv : Valid12 g) :
    ∃ o ∈ g.objs, o.zone = .stack ∧ y.p.ctrl = o.p.ctrl ∧ y.p.has SB.Flag.sick = true := by
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hy
    rcases hy with ⟨hy, _⟩ | rfl
    · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
    · exact ⟨o, hm, hp.2, by rw [entCopyZ_ctrl, entS_ctrl, entO_ctrl]; simp [entCtl_none g o _, zctl, hp.2], by rw [entCopyZ_sick]; simp [entS, entO, SB.Flag.sick, Nat.testBit_or]⟩

/-! ## 400.7 an object that changes zones becomes a new object

Every zone change in the loop builds the new object with `SB.Perm.reborn`: no damage (and no
deathtouch mark), no counters of any kind (plus-one, minus-one, limited, keyword, lore), untapped,
unattached, summoning-sick, printed loyalty/defense. Covered: resolution (moveStackObj),
casting (toStack), playing a land (toBf), effects (moveTo, moveBf, firstTo/moveFirst),
drawing (drawL), SBA deaths (Game.act, renumbered by Game.run).
-/

/-- the state of a brand-new object (400.7) -/
def NewObj (p : SB.Perm) : Prop :=
  p.damage = 0 ∧ p.dt = false ∧ p.tapped = false ∧ p.plus = 0 ∧ p.minus = 0 ∧ p.capped = 0 ∧
  p.kwc = 0 ∧ p.lore = 0 ∧ p.attached = none ∧ p.has SB.Flag.sick = true ∧ p.des = []   -- GAPS 134: no designations

theorem reborn_new (p : SB.Perm) : NewObj p.reborn := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp [SB.Flag.sick, Nat.testBit_or]

theorem NewObj_id (p : SB.Perm) (i : Nat) (h : NewObj p) : NewObj { p with id := i } := h

/-- shape shared by moveTo/moveBf/moveStackObj/toStack/toBf: everything kept, plus one new object -/
theorem new_of_appP (P : SB.Perm → Prop) (g : Game) (l : List GO) (n : GO) (hn : P n.p) (hl : ∀ x ∈ l, x ∈ g.objs)
    (hv : Valid12 g) (y : GO) (hy : y ∈ l ++ [n]) (hi : y.p.id = g.fresh) : P y.p := by
  rcases List.mem_append.mp hy with hy | hy
  · exact absurd (hi ▸ hv.1 y (hl y hy)) (Nat.lt_irrefl _)
  · rw [List.mem_singleton.mp hy]; exact hn

/-- 614.12 (R27): a new object apart from what "enters tapped / with +1/+1 counters" effects gave it -/
def NewObjE (p : SB.Perm) : Prop := NewObj { p with tapped := false, plus := 0, lore := 0 }   -- W3b: lore counters it enters with (715.3a/b) are an entry effect too

theorem entO_newE (g : Game) (o : GO) (z : Zone) (p : SB.Perm) (h : NewObj p) : NewObjE (entO g o z p) := by
  obtain ⟨a, b, _, _, e, f, k, l, m, n, q⟩ := h
  unfold entO; split
  · exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, q⟩
  · unfold nrmP; split
    · have hs : p.kw.testBit SB.Flag.sick = true := n
      refine ⟨a, b, rfl, rfl, e, f, k, rfl, m, ?_, q⟩   -- R96: the normal set on the new object keeps its status
      show (kwWear _ p.kw).testBit SB.Flag.sick = true
      rw [kwWear_testBit, if_pos (by decide : statM.testBit SB.Flag.sick = true)]; exact hs
    · exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, q⟩

/-- R54: the resolving-spell entry hook keeps the NewObjE form (it changes only tapped/loyalty/ctrs) -/
theorem entS_newE (g : Game) (o : GO) (z : Zone) (p : SB.Perm) (h : NewObjE p) : NewObjE (entS g o z p) := by
  obtain ⟨a, b, _, _, e, f, k, l, m, n, q⟩ := h
  unfold entS; split
  · exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, q⟩
  · exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, q⟩

/-- R9: the copy record (616.1c) keeps a new object new (wear keeps every status field, kwWear the status flags) -/
theorem entCopyZ_newE (g : Game) (o : GO) (z : Zone) (p : SB.Perm) (h : NewObjE p) : NewObjE (entCopyZ g o z p) := by
  obtain ⟨a, b, _, _, e, f, k, l, m, n, q⟩ := h
  have hs : statM.testBit SB.Flag.sick = true := by decide
  unfold entCopyZ entCopy; split
  · split
    · exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, q⟩
    · split
      · refine ⟨a, b, rfl, rfl, e, f, k, rfl, m, ?_, q⟩
        simp only [SB.Perm.has] at n ⊢; simp only [wear]; rw [kwWear_testBit, hs]; exact n
      · exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, q⟩
  · exact ⟨a, b, rfl, rfl, e, f, k, rfl, m, n, q⟩

theorem new_of_app (g : Game) (l : List GO) (n : GO) (hn : NewObj n.p) (hl : ∀ x ∈ l, x ∈ g.objs)
    (hv : Valid12 g) (y : GO) (hy : y ∈ l ++ [n]) (hi : y.p.id = g.fresh) : NewObj y.p := by
  rcases List.mem_append.mp hy with hy | hy
  · exact absurd (hi ▸ hv.1 y (hl y hy)) (Nat.lt_irrefl _)
  · rw [List.mem_singleton.mp hy]; exact hn

theorem new_moveTo (g : Game) (o : GO) (z : Zone) (hv : Valid12 g) (y : GO) (hy : y ∈ (moveTo g o z).objs)
    (hi : y.p.id = g.fresh) : NewObj y.p :=
  new_of_app g _ _ (reborn_new _) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

theorem new_moveBf (g : Game) (t : Nat) (z : Zone) (hv : Valid12 g) (y : GO) (hy : y ∈ (moveBf g t z).objs)
    (hi : y.p.id = g.fresh) : NewObj y.p := by
  unfold moveBf at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · exact new_of_app g _ _ (reborn_new _) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

theorem new_moveStackObj (g : Game) (t : Nat) (z : Zone) (hv : Valid12 g) (y : GO)
    (hy : y ∈ (moveStackObj g t z).objs) (hi : y.p.id = g.fresh) : NewObjE y.p := by
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · exact new_of_appP NewObjE g _ _ (entCopyZ_newE _ _ _ _ (entS_newE _ _ _ _ (entO_newE _ _ _ _ (reborn_new _)))) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

theorem new_toStack (g : Game) (o : GO) (hv : Valid12 g) (y : GO) (hy : y ∈ (toStack g o).objs)
    (hi : y.p.id = g.fresh) : NewObj y.p :=
  new_of_app g _ _ (reborn_new _) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

theorem new_toBf (g : Game) (o : GO) (hv : Valid12 g) (y : GO) (hy : y ∈ (Gm.toBf g o).objs)
    (hi : y.p.id = g.fresh) : NewObjE y.p :=
  new_of_appP NewObjE g _ _ (entCopyZ_newE _ _ .battlefield _ (entO_newE _ _ _ _ (reborn_new _))) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

theorem new_firstTo (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event),
    firstTo q z f l = some r → ∀ y ∈ r.1, y ∈ l ∨ NewObj y.p
  | [], _, h, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, y, hy => by
    simp only [firstTo] at h
    split at h
    · cases h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (reborn_new _)
      · exact Or.inl (List.mem_cons_of_mem _ hy)
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl List.mem_cons_self
      · rcases new_firstTo q z f xs r' hr' y hy with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h1

theorem new_moveFirst (q : GO → Bool) (z : Zone) (g : Game) (hv : Valid12 g) (y : GO)
    (hy : y ∈ (moveFirst q z g).objs) (hi : y.p.id = g.fresh) : NewObj y.p := by
  unfold moveFirst at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · rename_i r hr
    rcases new_firstTo q z g.fresh g.objs r hr y hy with h | h
    · exact absurd (hi ▸ hv.1 y h) (Nat.lt_irrefl _)
    · exact h

theorem new_drawG (ap : Nat) (g : Game) (hv : Valid12 g) (y : GO) (hy : y ∈ (drawG ap g).objs)
    (hi : y.p.id = g.fresh) : NewObj y.p := by
  unfold drawG at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · rename_i r hr
    rw [drawL_eq] at hr
    rcases new_firstTo _ _ g.fresh g.objs r hr y hy with h | h
    · exact absurd (hi ▸ hv.1 y h) (Nat.lt_irrefl _)
    · exact h

/-- SBA deaths (704.5f-m etc.): an object the SBA moves to another zone is a new object -/
theorem new_act (V : SB.G) (o o' : GO) (h : Gm.act V o = some o') (hz : o'.zone ≠ o.zone) : NewObj o'.p := by
  unfold Gm.act at h
  by_cases hb : onBf o = true
  · rw [if_pos hb] at h
    by_cases hd : SB.dies V o.p = true
    · rw [if_pos hd] at h
      by_cases h1 : (V.dout o.p.id == 1 && dmgOnly V o) = true
      · rw [if_pos h1] at h; cases h; exact absurd rfl hz
      rw [if_neg h1] at h
      by_cases h2 : (V.dout o.p.id == 2 && dmgOnly V o) = true
      · rw [if_pos h2] at h; cases h; exact absurd rfl hz
      rw [if_neg h2] at h
      by_cases h3 : (V.dout o.p.id == 3 && dmgOnly V o && o.p.ctrs.contains SB.CK.shield) = true
      · rw [if_pos h3] at h; cases h; exact absurd rfl hz
      rw [if_neg h3] at h; cases h; exact reborn_new _
    · rw [if_neg hd] at h; cases h; exact absurd rfl hz
  · rw [if_neg hb] at h
    split at h
    · cases h
    · split at h
      · cases h; exact reborn_new _
      · cases h; exact absurd rfl hz

/-- THEOREM (400.7, all moves of the loop): whatever moved, the object it became — numbered by the
game's fresh counter — has no damage, no counters, no designations (GAPS 134), is untapped (a land
played or a resolving permanent spell: apart from "enters tapped / with +1/+1 counters" effects, 614.12, NewObjE),
unattached and summoning-sick -/
theorem new_object (g : Game) (hv : Valid12 g) (y : GO) (hi : y.p.id = g.fresh) :
    (∀ o z, y ∈ (moveTo g o z).objs → NewObj y.p) ∧
    (∀ t z, y ∈ (moveBf g t z).objs → NewObj y.p) ∧
    (∀ t z, y ∈ (moveStackObj g t z).objs → NewObjE y.p) ∧
    (∀ o, y ∈ (toStack g o).objs → NewObj y.p) ∧
    (∀ o, y ∈ (Gm.toBf g o).objs → NewObjE y.p) ∧
    (∀ q z, y ∈ (moveFirst q z g).objs → NewObj y.p) ∧
    (∀ ap, y ∈ (drawG ap g).objs → NewObj y.p) :=
  ⟨fun o z h => new_moveTo g o z hv y h hi, fun t z h => new_moveBf g t z hv y h hi,
   fun t z h => new_moveStackObj g t z hv y h hi, fun o h => new_toStack g o hv y h hi,
   fun o h => new_toBf g o hv y h hi, fun q z h => new_moveFirst q z g hv y h hi,
   fun ap h => new_drawG ap g hv y h hi⟩

/-! ## 303.4 enchant restriction vs the current host, Auras on players, 303.4g, reconfigure -/

/-- THEOREM (303.4a/c + 704.5m): the enchant restriction is checked against the host as it is NOW:
an Aura whose host no longer matches its restriction (kind ≠ 0) is put into the graveyard by the
next SBA check -/
theorem aura_host_mismatch_dies (V : SB.G) (o : SB.Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hm : ∀ x ∈ V.bf, x.id = t → SB.hostOK o.enchK o.ctrl x = false) : SB.dies V o = true := by
  have : V.bf.any (fun x => x.id == t && SB.hostA o x) = false := by
    rw [List.any_eq_false]; intro x hx; cases hxi : (x.id == t) <;> simp_all [SB.hostA]
  simp [SB.dies, ha, hat, this]

/-- THEOREM (303.4a + 704.5m, general restriction): an Aura whose CURRENT host fails its general
enchant condition (any HostP: power, tapped, counters, flags, types, combinations) is put into the
graveyard by the next SBA check -/
theorem aura_hostP_dies (V : SB.G) (o : SB.Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hm : ∀ x ∈ V.bf, x.id = t → o.enchP.eval o.ctrl x = false) : SB.dies V o = true := by
  have : V.bf.any (fun x => x.id == t && SB.hostA o x) = false := by
    rw [List.any_eq_false]; intro x hx; cases hxi : (x.id == t) <;> simp_all [SB.hostA]
  simp [SB.dies, ha, hat, this]

/-- THEOREM (303.4, enchant player): an Aura spell targeting a player enters enchanting that player -/
theorem aura_spell_enchants_player (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG)
    (hx : isSpell x = true) (q : Nat) (hf : ts.find? ok = some (.pl q)) (o : GO)
    (ho : findBf s.g (s.g.fresh - 1) = some o) (ha : o.p.aura = true) (hk : o.p.enchK = 4)
    (hq : q < s.g.pls.length) :
    ∃ y ∈ (auraRes ts ok x s).g.objs, y.p.id = o.p.id ∧ y.zone = .battlefield ∧ y.p.attachedPl = some q := by
  have hid : o.p.id = s.g.fresh - 1 := by
    have := List.find?_some ho; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hr : auraRes ts ok x s = { s with g := attachPG s.g o.p.id q } := by
    simp [auraRes, hx, hf, ho, ha, attachT]
  rw [hr]
  exact attachPG_does s.g o.p.id q o (hid ▸ ho) ha hk hq

/-- THEOREM (303.4g, in the effect language): "put Aura card t onto the battlefield attached to h"
when it can't legally enchant h leaves the game unchanged (the card stays in its zone) -/
theorem aura_put_stays (g : Game) (t h : Nat) (o hh : GO) (ho : findCard g t = some o)
    (hb : findBf g h = some hh) (ha : o.p.aura = true) (hl : attachLegal (asNew g o) hh = false) :
    (EffI.putOnto t h).run g = g := putOnto_aura_stays g t h o hh ho hb ha hl

end CR.CardTypes

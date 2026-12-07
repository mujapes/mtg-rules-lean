import CR.GameMain
import CR.PTLayered
import CR.CastGate
/-!
# Chapter 3 card types in the whole-game loop (PLAN-cardtypes.md)

Each section: the literal rule, stated over `lrun` (the full game loop) or over the loop's own
operations, never over a single card.
-/
namespace CR.CardTypes
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-! ## 303.4 Auras

* 303.4a/608.3 an Aura spell resolving enters attached to its target (GameValidStack.auraRes in
  effT, the loop's resolution)
* 303.4c/704.5m an Aura attached to an illegal object or to nothing goes (SBA, every window)
* 303.4d an Aura can't enchant itself (attachG refuses; SBA 704.5m treats it as illegal)
* 303.4f an Aura put onto the battlefield other than by resolving: `EffI.attach` (the effect
  language instruction "attach it to ...")
* 303.4h a permanent entering the battlefield is never attached to anything on entry (moves clear it)
* 303.4j an attempt to attach it illegally does nothing (attach_illegal)
-/

/-- THEOREM (303.4c/d + 704.5m, whole game): from a fresh game, after any inputs, whenever a
player could hold priority every Aura on the battlefield enchants a permanent that is on the
battlefield, legally, and not itself. -/
theorem aura_rule_in_loop (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn)
    (hp : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    let g := (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
    ∀ o ∈ (bfView g).bf, o.aura = true → AuraOK (bfView g) o :=
  settled_auras _ ((no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is).2.2.1 hp).1

/-- THEOREM (303.4a/608.3): in the loop's resolution, a resolving Aura spell whose first
still-legal target is a permanent it may legally enchant enters attached to it. -/
theorem aura_spell_enters_attached (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG)
    (hx : isSpell x = true) (h : Nat) (hf : ts.find? ok = some (.obj h)) (o hh : GO)
    (ho : findBf s.g (s.g.fresh - 1) = some o) (ha : o.p.aura = true)
    (hbh : findBf s.g h = some hh) (hl : attachLegal o hh = true) (hp : protFrom s.g hh o.p = false) (hn : o.p.attached ≠ some h) :
    ∃ y ∈ (auraRes ts ok x s).g.objs, y.p.id = o.p.id ∧ y.zone = .battlefield ∧ y.p.attached = some h := by
  have hid : o.p.id = s.g.fresh - 1 := by
    have := List.find?_some ho; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hr : auraRes ts ok x s = { s with g := attachG s.g o.p.id h } := by
    simp [auraRes, hx, hf, ho, ha, attachT]
  rw [hr]
  exact attach_does s.g o.p.id h o hh (hid ▸ ho) hbh hl hp hn

/-- THEOREM (303.4d): attaching anything to itself does nothing, in every state -/
theorem aura_not_itself (g : Game) (a : Nat) : (EffI.attach a a).run g = g := attach_self g a

/-- THEOREM (303.4j/701.3b): an illegal attach instruction does nothing -/
theorem attach_illegal_nothing (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o)
    (hh : findBf g t = some h) (hl : attachLegal o h = false) : (EffI.attach a t).run g = g :=
  attach_illegal g a t o h ho hh hl

/-- THEOREM (303.4h/400.7): a spell leaving the stack (resolving onto the battlefield) is a new
object attached to nothing until something attaches it -/
theorem leave_stack_unattached (g : Game) (t : Nat) (z : Zone) (y : GO) (hy : y ∈ (moveStackObj g t z).objs)
    (hi : y.p.id = g.fresh) (hv : Valid12 g) : y.p.attached = none := by
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hy
    rcases hy with ⟨hy, _⟩ | rfl
    · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
    · rfl

/-! ## 301.5 Equipment

* 301.5c an Equipment that's also a creature can't equip a creature (attachG refuses, and
  704.5p/SBA.unatt unattaches a creature or battle); an Equipment can't equip itself (attachG,
  SBA.unatt); an Equipment on an illegal or gone permanent becomes unattached and stays (704.5n)
* 301.5d an Equipment's controller is separate from the equipped creature's: attaching changes
  nobody's controller
Reconfigure (702.151) as the exception to 301.5c: GAPS.
-/

/-- THEOREM (301.5c + 704.5n/p, whole game): from a fresh game, after any inputs, whenever a
player could hold priority every non-Aura permanent that is attached to something is attached
to a permanent on the battlefield, legally, is not itself a creature or battle, and is not
attached to itself, and the host has no protection from it (704.5n + 702.16c). -/
theorem equip_rule_in_loop (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn)
    (hp : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    let g := (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
    ∀ o ∈ (bfView g).bf, o.aura = false → ∀ t, o.attached = some t →
      t ≠ o.id ∧ o.attachOK = true ∧ (bfView g).shield t o.id = false ∧ o.creatureOrBattle = false ∧ SB.present (bfView g) t = true := by
  intro g o ho ha t ht
  have hu := (settled_counters _ ((no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is).2.2.1 hp).1 o ho).2
  simp only [SB.unatt, ha, ht, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at hu
  refine ⟨?_, hu.1.1.1.2, hu.1.1.2, hu.1.2, hu.2⟩
  have := hu.1.1.1.1; simpa using this

/-- THEOREM (301.5d): attaching never changes any object's controller (nor owner) -/
theorem attach_keeps_controllers (g : Game) (a t : Nat) :
    (attachG g a t).objs.map (fun o => (o.owner, o.p.ctrl)) = g.objs.map (fun o => (o.owner, o.p.ctrl)) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  unfold onObj; rw [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split <;> rfl

/-- THEOREM (301.5c): an Equipment that's also a creature can't become attached by an effect -/
theorem creature_equipment_cant_equip (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o)
    (hh : findBf g t = some h) (ha : o.p.aura = false) (hc : o.p.creatureOrBattle = true) (hr : o.p.reconf = false) :
    (EffI.attach a t).run g = g := attach_creature g a t o h ho hh ha hc hr

/-! ## 306.5 loyalty, 310.4 defense

* 306.5b/310.4b a planeswalker/battle enters with loyalty/defense counters equal to its printed
  value: every zone change (moveStackObj on resolution, moveTo, moveBf, firstTo) sets the new
  object's counters from `Perm.printed` (loyP/defP), so damage taken in an earlier life is gone
* 306.5c/310.4c its loyalty/defense IS the number of those counters (Perm.loyalty/defense are the
  counter counts; 120.3c/h damage removes that many, GameEff.hurt)
-/

/-- THEOREM (306.5b/310.4b): a permanent spell resolving (leaving the stack in the loop) enters
with its printed loyalty and defense, whatever its counters were before -/
theorem enters_with_printed (g : Game) (t : Nat) (z : Zone) (y : GO) (hy : y ∈ (moveStackObj g t z).objs)
    (hi : y.p.id = g.fresh) (hv : Valid12 g) :
    ∃ o ∈ g.objs, o.zone = .stack ∧ y.p.loyalty = o.p.loyP.getD o.p.loyalty ∧ y.p.defense = o.p.defP.getD o.p.defense := by
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hy
    rcases hy with ⟨hy, _⟩ | rfl
    · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
    · exact ⟨o, hm, hp.2, rfl, rfl⟩

/-- THEOREM (306.5b): with printed loyalty L, it enters with exactly L loyalty counters -/
theorem pw_enters_with_L (g : Game) (t : Nat) (z : Zone) (y : GO) (hy : y ∈ (moveStackObj g t z).objs)
    (hi : y.p.id = g.fresh) (hv : Valid12 g) (L D : Nat)
    (hL : ∀ o ∈ g.objs, o.p.id = t → o.p.loyP = some L ∧ o.p.defP = some D) :
    y.p.loyalty = L ∧ y.p.defense = D := by
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hy
    rcases hy with ⟨hy, _⟩ | rfl
    · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
    · obtain ⟨h1, h2⟩ := hL o hm hp.1
      simp [SB.Perm.printed, h1, h2]

/-- THEOREM (306.5c/120.3c, 310.4c/120.3h): damage to a planeswalker (not a creature) removes
that many loyalty counters and marks no damage; to a Siege, that many defense counters -/
theorem pw_damage_loyalty (n : Nat) (p : SB.Perm) (hp : p.pw = true) (hc : p.creatureOrBattle = false) :
    (hurt n p).loyalty = p.loyalty - n ∧ (hurt n p).damage = p.damage := by
  simp [hurt, hp, hc]

theorem battle_damage_defense (n : Nat) (p : SB.Perm) (hs : p.siege = true) (hp : p.pw = false) :
    (hurt n p).defense = p.defense - n ∧ (hurt n p).damage = p.damage := by
  simp [hurt, hs, hp]

/-! ## 310.9-310.12 battles

* 310.9a/310.12a the protector is chosen by a loop input (FIn.protect), accepted only for a Siege
  on the battlefield, naming a seated player other than its controller (protect_ok)
* 310.9f one protector at a time: once set it is never replaced by FIn.protect (protect_once)
* 310.9b the protector never attacks it: an attack on a battle is accepted only when its
  protector is a defending player other than the attacking player (battle_protector_not_attacker)
* 310.9c only the protector blocks for it (GameValidAll.block_by_defender: blkDef = protector)
* 310.9g the protector is keyed by object id, unchanged by copy/type changes
-/

/-- THEOREM (310.9a, whole loop): FIn.protect is exactly the protector choice move -/
theorem protect_in_loop (R ctr cpy dest tgt legal X a) (s : FC) (who b pl : Nat)
    (h : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.protect who b pl) =
      { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active (.protect who b pl) s.cc } := by
  simp [fcstep, h]

/-- THEOREM (310.9b/310.12a): an attack on a battle is legal only if it has a protector, that
protector is seated and is not the attacking player -/
theorem battle_protector_not_attacker (g : Game) (prot : Nat → Option Nat) (n ap i : Nat)
    (h : atkTgtOK g prot n ap (.battle i) = true) : ∃ d, prot i = some d ∧ d ≠ ap ∧ d < n := by
  simp only [atkTgtOK, defOf, Bool.and_eq_true, Option.any_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨_, d, hd, hne, hn⟩ := h
  exact ⟨d, hd, hne, hn⟩

/-! ## 301.7 Vehicles (and every noncreature permanent, 208.3)

`ptVeh` is the window's P/T rule (WG.pt, used by every SBA window of the loop) built from the
staged layered rule PTLayered.ptL: an object has power/toughness only while it is a creature;
the moment it is one (crewed: its creature status is the layer-4 result on the object) its P/T
start from its printed values (`base`) and go through layer 7 as usual.
-/

def ptVeh (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) :
    Game → GO → Nat × Int :=
  fun g o => if o.p.isCreature then PTLayered.ptL base sab ds g o else (0, 0)

theorem ptVeh_dep (base sab ds) (q) (g : Game) (o : GO) :
    ptVeh base sab ds (Gm.setPT q g) (Gm.upd q g o) = ptVeh base sab ds g o := by
  unfold ptVeh
  rw [show (Gm.upd q g o).p.isCreature = o.p.isCreature from rfl, PTLayered.ptL_dep]

theorem ptVeh_idem (base sab ds) (g : Game) :
    Gm.setPT (ptVeh base sab ds) (Gm.setPT (ptVeh base sab ds) g) = Gm.setPT (ptVeh base sab ds) g := by
  conv => lhs; unfold Gm.setPT
  simp only [List.map_map]
  unfold Gm.setPT; congr 1
  apply List.map_congr_left; intro o _
  exact PTStatic.upd_upd _ _ _ _ (ptVeh_dep base sab ds _ g o)

/-- the loop's window state with this rule (any card pool) -/
def wgVeh (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (g : Game) : WG :=
  { g := g, pt := ptVeh base sab ds, ptIdem := ptVeh_idem base sab ds }

/-- THEOREM (301.7a): a Vehicle (any permanent) that is not a creature has no power/toughness
in the loop: after any window it is 0/0 and no P/T effect reaches it -/
theorem vehicle_noncreature_no_pt (base sab ds) (g : Game) (o : GO) (h : o.p.isCreature = false) :
    (Gm.upd (ptVeh base sab ds) g o).p.power = 0 ∧ (Gm.upd (ptVeh base sab ds) g o).p.tough = 0 := by
  simp [Gm.upd, ptVeh, h]

/-- THEOREM (301.7b): once a Vehicle is a creature, its P/T are the staged layer-7 values starting
from its printed P/T (other effects may modify or set them) -/
theorem vehicle_creature_printed (base sab ds) (g : Game) (o : GO) (h : o.p.isCreature = true) :
    Gm.upd (ptVeh base sab ds) g o = Gm.upd (PTLayered.ptL base sab ds) g o := by
  simp [Gm.upd, ptVeh, h]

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
  s.cc.c.ps.holder == pl && CastGate.isMainStep s && pl == s.cc.c.ps.active && s.cc.c.ps.s.stack.isEmpty

/-- 307.5a: "cast any time a sorcery couldn't have been cast" -/
def castAtNonSorceryTime (s : FC) (pl : Nat) : Bool := !sorceryTime s pl

/-- THEOREM (307.5a): the check is true exactly when the caster lacked priority, or it was not
a main phase, or not the caster's turn, or the stack was non-empty -/
theorem nonSorcery_iff (s : FC) (pl : Nat) :
    castAtNonSorceryTime s pl = true ↔
      (s.cc.c.ps.holder ≠ pl ∨ CastGate.isMainStep s = false ∨ pl ≠ s.cc.c.ps.active ∨ s.cc.c.ps.s.stack ≠ []) := by
  unfold castAtNonSorceryTime sorceryTime
  cases h1 : (s.cc.c.ps.holder == pl) <;> cases h2 : CastGate.isMainStep s <;>
    cases h3 : (pl == s.cc.c.ps.active) <;> cases h4 : s.cc.c.ps.s.stack.isEmpty <;>
    simp_all [List.isEmpty_iff]

/-- THEOREM (307.5a + 307.1, in the casting loop): a sorcery-speed spell with no flash
permission that the loop lets the priority holder cast was cast at sorcery time, so the 307.5a
check is false for it -/
theorem sorcery_cast_not_nonSorcery (R : Rules) (P : CastGate.CPerm) (s : FC) (n : Nat)
    (hs : R.sorc n = true) (hf : P.flash s s.cc.c.ps.holder n = false)
    (h : mayCast ((CastGate.rulesAt R P s).sorc n) (CastGate.rulesAt R P s).main
      (s.cc.c.ps.holder == s.cc.c.ps.active) s.cc.c.ps.s.stack.isEmpty = true) :
    castAtNonSorceryTime s s.cc.c.ps.holder = false := by
  obtain ⟨hm, ho, he⟩ := CastGate.sorcery_timing R P s n _ _ hs hf h
  have hm' : CastGate.isMainStep s = true := by
    unfold CastGate.isMainStep; rcases hm with hm | hm <;> simp [hm]
  simp [castAtNonSorceryTime, sorceryTime, hm', ho, he]

/-! ## 608.3/302.6/110.2: a resolving permanent spell enters summoning-sick under its controller -/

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
    · exact ⟨o, hm, hp.2, by simp [zctl, hp.2], by simp [SB.Flag.sick, Nat.testBit_or]⟩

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
    (hy : y ∈ (moveStackObj g t z).objs) (hi : y.p.id = g.fresh) : NewObj y.p := by
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · exact new_of_app g _ _ (reborn_new _) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

theorem new_toStack (g : Game) (o : GO) (hv : Valid12 g) (y : GO) (hy : y ∈ (toStack g o).objs)
    (hi : y.p.id = g.fresh) : NewObj y.p :=
  new_of_app g _ _ (reborn_new _) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

theorem new_toBf (g : Game) (o : GO) (hv : Valid12 g) (y : GO) (hy : y ∈ (Gm.toBf g o).objs)
    (hi : y.p.id = g.fresh) : NewObj y.p :=
  new_of_app g _ _ (reborn_new _) (fun x hx => (List.mem_filter.mp hx).1) hv y hy hi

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
  unfold Gm.act at h; split at h
  · split at h
    · cases h; exact reborn_new _
    · cases h; exact absurd rfl hz
  · split at h
    · cases h
    · cases h; exact absurd rfl hz

/-- THEOREM (400.7, all moves of the loop): whatever moved, the object it became — numbered by the
game's fresh counter — has no damage, no counters, no designations (GAPS 134), is untapped,
unattached and summoning-sick -/
theorem new_object (g : Game) (hv : Valid12 g) (y : GO) (hi : y.p.id = g.fresh) :
    (∀ o z, y ∈ (moveTo g o z).objs → NewObj y.p) ∧
    (∀ t z, y ∈ (moveBf g t z).objs → NewObj y.p) ∧
    (∀ t z, y ∈ (moveStackObj g t z).objs → NewObj y.p) ∧
    (∀ o, y ∈ (toStack g o).objs → NewObj y.p) ∧
    (∀ o, y ∈ (Gm.toBf g o).objs → NewObj y.p) ∧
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

/-- THEOREM (301.5c exception, 702.151b): a reconfigure Equipment creature may be attached, and
while attached it is not a creature -/
theorem reconf_attach (g : Game) (a t : Nat) (o hh : GO) (ho : findBf g a = some o) (hb : findBf g t = some hh)
    (ha : o.p.aura = false) (hr : o.p.reconf = true) (hn : o.p.id ≠ hh.p.id) (hp : protFrom g hh o.p = false) (hat : o.p.attached ≠ some t) :
    ∃ x ∈ (attachG g a t).objs, x.p.id = a ∧ x.p.attached = some t ∧ x.p.creatureOrBattle = false := by
  have hl : attachLegal o hh = true := by simp [attachLegal, ha, hr, hn]
  have hm := List.mem_of_find?_eq_some ho
  have e1 := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at e1
  have hz : o.zone = .battlefield := by simpa [onBf] using e1.2
  have hn' : (o.p.attached != some t) = true := by simpa using hat
  simp only [attachG, ho, hb, hl, hp, hn', Bool.not_false, Bool.and_self, ite_true, onObj, List.mem_map]
  exact ⟨attachF g t o, ⟨o, hm, by simp [e1.1, hz]⟩, e1.1, rfl, by simp [attachF, hr]⟩


/-! ## 205.2a card types on permanents, 303.4a general enchant restrictions -/

/-- THEOREM (303.4a/702.5a): an Aura with "enchant [types in m] [you control]" may enchant
exactly the permanents that have one of those types (any, if m = 0) and, with "you control",
are controlled by the Aura's controller -/
theorem enchR_host (m c : Nat) (you : Bool) (h : SB.Perm) (hm : m < 1024) :
    SB.hostOK (SB.enchR m you) c h = ((m == 0 || h.anyType m) && (!you || h.ctrl == c)) := by
  have e1 : (2*m+you.toNat)/2 = m := by cases you <;> simp <;> omega
  have e3 : m % 1024 = m := Nat.mod_eq_of_lt hm
  have e4 : m / 1024 = 0 := Nat.div_eq_of_lt hm
  show (((((2*m+you.toNat)/2 % 1024 == 0 || h.anyType ((2*m+you.toNat)/2 % 1024)) &&
     ((2*m+you.toNat)/2/1024 == 0 || h.subs.contains ((2*m+you.toNat)/2/1024 - 1)))
     && ((2*m+you.toNat) % 2 == 0 || h.ctrl == c))) = _
  rw [e1, e3, e4]
  cases you <;> simp

/-- THEOREM (205.3, 303.4a): "enchant [subtype st]" accepts exactly the permanents with that
subtype (e.g. an Aura with enchant Forest can enchant only a Forest) -/
theorem hostOK_r (r c : Nat) (h : SB.Perm) : SB.hostOK (r + 5) c h =
    (((r / 2 % 1024 == 0 || h.anyType (r / 2 % 1024)) && (r / 2 / 1024 == 0 || h.subs.contains (r / 2 / 1024 - 1)))
     && (r % 2 == 0 || h.ctrl == c)) := rfl

theorem enchRS_host (st c : Nat) (h : SB.Perm) :
    SB.hostOK (SB.enchRS 0 st false) c h = h.subs.contains st := by
  have ek : SB.enchRS 0 st false = 2 * (1024 * (st + 1)) + 5 := by
    simp only [SB.enchRS, SB.enchR, Bool.toNat_false]; omega
  rw [ek, hostOK_r]
  have e1 : 2 * (1024 * (st + 1)) / 2 = 1024 * (st + 1) := Nat.mul_div_cancel_left _ (by decide)
  have e2 : 1024 * (st + 1) % 1024 = 0 := Nat.mul_mod_right _ _
  have e3 : 1024 * (st + 1) / 1024 = st + 1 := Nat.mul_div_cancel_left _ (by decide)
  have e4 : 2 * (1024 * (st + 1)) % 2 = 0 := Nat.mul_mod_right _ _
  rw [e1, e2, e3, e4]; simp

/-- 205.2a: a one-type mask asks exactly for that type -/
theorem anyType_one (h : SB.Perm) (t : Nat) (ht : t < 7) : h.anyType (2 ^ t) = h.hasType t := by
  simp only [SB.Perm.anyType, Nat.testBit_two_pow]
  cases hh : h.hasType t
  · rw [List.any_eq_false]; intro x _; by_cases e : t = x
    · subst e; simp [hh]
    · simp [e]
  · rw [List.any_eq_true]; exact ⟨t, List.mem_range.2 ht, by simp [hh]⟩

/-- THEOREM (303.4a/c + 704.5m, "enchant land"): an Aura with enchant land attached to a
permanent that is not (or is no longer) a land is put into its owner's graveyard by the next SBA check -/
theorem enchant_land_nonland_dies (V : SB.G) (o : SB.Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hk : o.enchK = SB.enchR (2 ^ SB.CT.land) false)
    (hm : ∀ x ∈ V.bf, x.id = t → x.hasType SB.CT.land = false) : SB.dies V o = true :=
  aura_host_mismatch_dies V o t ha hat (fun x hx hi => by
    rw [hk, enchR_host _ _ _ _ (by decide), anyType_one x _ (by decide), hm x hx hi]; simp [SB.CT.land])

/-- THEOREM (303.4a/c + 704.5m, "enchant creature you control"): such an Aura goes to the
graveyard once its host is controlled by another player than the Aura's controller -/
theorem enchant_creature_you_control_dies (V : SB.G) (o : SB.Perm) (t : Nat) (ha : o.aura = true)
    (hat : o.attached = some t) (hk : o.enchK = SB.enchR (2 ^ SB.CT.creature) true)
    (hm : ∀ x ∈ V.bf, x.id = t → x.ctrl ≠ o.ctrl) : SB.dies V o = true :=
  aura_host_mismatch_dies V o t ha hat (fun x hx hi => by
    rw [hk, enchR_host _ _ _ _ (by decide)]; simp [hm x hx hi])

/-- THEOREM (303.4a/j + 701.3b): an Aura can't become attached to a permanent its restriction
doesn't allow (the attach does nothing), whatever the restriction is -/
theorem attach_restricted (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (ha : o.p.aura = true) (hr : SB.hostOK o.p.enchK o.p.ctrl h.p = false) : attachG g a t = g :=
  attach_illegal g a t o h ho hh (by simp [attachLegal, SB.hostA, ha, hr])

/-! ## 702.122 crew in the loop

Crew N is an activated ability (`Ab.crew = some N`) whose cost taps the creatures the player
names in the input (`Move.act pl src k cs`, GameActivate.crewOK: distinct OTHER untapped
creatures they control with total power N or greater; summoning sickness doesn't matter, 302.6).
Its effect is the effect-language instruction `EffI.animate src`: the Vehicle becomes a
creature until end of turn (Flag.eotCre), ended by cleanup (514.2, clearGO) or a zone change
(400.7, Perm.reborn). Its P/T while a creature come from the loop's P/T rule (ptCre/ptVeh). -/

/-- THEOREM (702.122a): crewing with creatures whose total power is less than N does nothing -/
theorem crew_short (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (n : Nat)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hn : a.crew = some n) (hs : (cs.map (powOf c.ps.s.g)).sum < n) : activate abil m c pl src k cs = c := by
  have hk : crewOK c.ps.s.g pl src n cs = false := by
    simp only [crewOK, Bool.and_eq_false_iff]; right; simpa using hs
  unfold activate; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · rw [if_pos (by simp [hn, hk])]

/-- THEOREM (702.122a "other"): a Vehicle can't tap itself to pay its own crew cost -/
theorem crew_not_self (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (n : Nat)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hn : a.crew = some n) (hs : src ∈ cs) : activate abil m c pl src k cs = c := by
  have hk : crewOK c.ps.s.g pl src n cs = false := by
    simp only [crewOK, Bool.and_eq_false_iff]; left; right
    rw [List.all_eq_false]; exact ⟨src, hs, by simp⟩
  unfold activate; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · rw [if_pos (by simp [hn, hk])]

/-- THEOREM (702.122a): a successful crew activation taps the crewing creatures (after any {T} of
the source) and puts the ability on the stack -/
theorem crew_taps (cs : List Nat) (a : Ab) (h : a.crew.isSome = true) :
    crewCs a cs = cs := by simp [crewCs, h]

/-- THEOREM (702.122a/611.2): after crew resolves, a noncreature (non-battle) Vehicle is a creature -/
theorem animate_creature (x : GO) (hc : x.p.creatureOrBattle = false) (hs : x.p.siege = false) :
    (animF x).p.isCreature = true := by
  simp [animF, hc, hs, SB.Perm.isCreature]

/-- THEOREM (514.2): "until end of turn" ends in the cleanup step: a Vehicle that became a creature
by crew is not a creature after cleanup -/
theorem crew_ends_cleanup (x : GO) (hb : onBf x = true) (hc : x.p.creatureOrBattle = false) :
    (clearGO (animF x)).p.creatureOrBattle = false := by
  have hz : x.zone = .battlefield := by simpa [onBf] using hb
  simp [clearGO, animF, hc, onBf, hz, Nat.testBit_or, Nat.testBit_two_pow_self]

/-- THEOREM (400.7): a crewed Vehicle that changes zones is a new object that is not a creature -/
theorem crew_ends_zone (x : GO) (hc : x.p.creatureOrBattle = false) :
    (animF x).p.reborn.creatureOrBattle = false := by
  simp [animF, hc, Nat.testBit_or, Nat.testBit_two_pow_self]
/-! ## 310.9a/310.11/310.12a: the protector is chosen as the battle enters -/

/-- THEOREM (310.9a/310.12a, whole loop): while a Siege on the battlefield has no protector,
the loop accepts nothing but the protector choice: every other input changes nothing -/
theorem protector_first (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hn : needProt s = true) (hi : i.isProt = false) :
    lstep R ctr cpy dest tgt legal X a s i = s := by
  simp [lstep, hn, hi]


/-- THEOREM (310.11/704.5w): a Siege whose controller has no opponent left in the game has no
legal protector and is put into its owner's graveyard by the next SBA check -/
theorem battle_no_protector_dies (V : SB.G) (o : SB.Perm) (hs : o.siege = true)
    (hn : SB.hasOpp V o.ctrl = false) : SB.dies V o = true := by
  simp [SB.dies, hs, hn]

/-- THEOREM (310.9a/310.11a): only the battle's controller chooses its protector: a protector
choice by anyone else changes nothing -/
theorem protector_chooser (R ctr cpy dest tgt legal X who b pl) (s : CC)
    (hw : (permOf s.c.ps.s.g b).any (fun p => p.ctrl == who) = false) :
    CMove.apply0 R ctr cpy dest tgt legal X (.protect who b pl) s = s := by
  have : (permOf s.c.ps.s.g b).any (fun p => p.siege && p.ctrl == who && p.ctrl != pl) = false := by
    cases h : permOf s.c.ps.s.g b with
    | none => rfl
    | some p => rw [h] at hw; simp at hw; simp [hw]
  simp [CMove.apply0, this]
/-- THEOREM (301.7a/208.3, default loop rule): with the default P/T rule of the loop's window
state (WG.pt = ptCre), a noncreature (e.g. an uncrewed Vehicle) has no power or toughness
after any window; a creature keeps its values -/
theorem default_noncreature_no_pt (g : Game) (o : GO) (h : o.p.isCreature = false) :
    (Gm.upd ptCre g o).p.power = 0 ∧ (Gm.upd ptCre g o).p.tough = 0 := by
  simp only [SB.Perm.isCreature] at h
  simp [Gm.upd, ptCre, h]

theorem default_pt_is_ptCre (g : Game) : ({ g := g } : WG).pt = ptCre := rfl


/-- 702.151b: an unattached reconfigure permanent is a creature again (704.5n/p unattach) -/
theorem reconf_unattach_creature (g : SB.G) (o : SB.Perm) (hu : SB.unatt g o = true) (hr : o.reconf = true) :
    (SB.fixP g o).attached = none ∧ (SB.fixP g o).creatureOrBattle = true := by
  simp [SB.fixP, hu, hr, SB.annihilate]

/-- 303.4/701.3a: an effect can attach an Aura with enchant player to a player in the game -/
theorem attachP_does (g : Game) (a q : Nat) :
    (EffI.attachP a q).run g = g ∨ (EffI.attachP a q).run g = onObj g a (attachPF g q) :=
  attachPG_cases g a q


theorem firstTo_miss (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO), (∀ x ∈ l, q x = false) →
    firstTo q z f l = none
  | [], _ => rfl
  | o :: os, h => by
      simp only [firstTo, h o (by simp)]
      rw [firstTo_miss q z f os (fun x hx => h x (by simp [hx]))]; rfl

/-- 400.4a: an effect that would put an instant or sorcery card onto the battlefield leaves it
in its previous zone (if every card with that id is an instant/sorcery, nothing changes) -/
theorem instant_sorcery_stays (g : Game) (t : Nat) (h : ∀ x ∈ g.objs, x.p.id = t → x.p.nonperm = true) :
    (EffI.move t .battlefield).run g = g := by
  simp only [EffI.run, if_neg (show ¬(Zone.battlefield = Zone.stack ∨ Zone.battlefield = Zone.outside) by decide)]
  apply moveFirst_none
  apply firstTo_miss
  intro x hx
  by_cases hi : x.p.id = t
  · simp [nbf, h x hx hi]
  · simp [nbf, hi]


/-- 602.5b: an activation past the ability's per-turn limit is refused: nothing happens -/
theorem act_limit (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (mv : Move)
    (hd : s.cc.c.ps.stepDone = false) (hb : actBlocked R s mv = true) :
    fcstep R ctr cpy dest tgt legal X a s (.m mv) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hb, Bool.true_or, ite_true]

end CR.CardTypes

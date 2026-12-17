import CR.GameMain
import CR.PTLayered
import CR.CastGate
-- part 1 of CR.CardTypes (lines 12-220 of the pre-split file; kernel/notes/module-splits.md)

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
    (ho : resolvedPermanent s.g x.1 = some o) (ha : o.p.aura = true)
    (hbh : findBf s.g h = some hh) (hl : attachLegal o hh = true) (hp : protFrom s.g hh o.p = false) (hn : o.p.attached ≠ some h)
    (reachable : attachmentHostInRange s.g o.p hh.p = true) :
    ∃ y ∈ (auraRes ts ok x s).g.objs, y.p.id = o.p.id ∧ y.zone = .battlefield ∧ y.p.attached = some h := by
  have hr : auraRes ts ok x s = { s with g := attachG s.g o.p.id h } := by
    simp [auraRes, hx, hf, ho, ha, attachT]
  rw [hr]
  exact attach_does s.g o.p.id h o hh (resolvedPermanent_onBf _ _ _ ho) hbh hl hp hn reachable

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
  · simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hy
    rcases hy with ⟨hy, _⟩ | rfl
    · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
    · rw [entCopyZ_attached, entS_attached, entO_attached]; simp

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
  simp only [SB.unatt, ha, ht, Bool.false_eq_true, if_false, Bool.or_eq_false_iff, Bool.not_eq_false'] at hu
  refine ⟨?_, hu.1.1.1.2, hu.1.1.2, hu.1.2, hu.2⟩
  have := hu.1.1.1.1; simpa using this

/-- THEOREM (301.5d): attaching never changes any object's controller (nor owner) -/
theorem attach_keeps_controllers (g : Game) (a t : Nat) :
    (attachG g a t).objs.map (fun o => (o.owner, o.p.ctrl)) = g.objs.map (fun o => (o.owner, o.p.ctrl)) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  unfold attachStamped onObj; rw [List.map_map]; apply List.map_congr_left; intro o _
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
/-- R54: the resolving-spell entry hook keeps defense; loyalty too unless an installed hook changes it -/
theorem entS_def (g : Game) (o : GO) (z : Zone) (p : SB.Perm) : (entS g o z p).defense = p.defense := by
  unfold entS; split <;> rfl
theorem entS_loy (g : Game) (o : GO) (z : Zone) (p : SB.Perm) (hH : g.phyl.find? (·.1 == o.p.id) = none) :
    (entS g o z p).loyalty = p.loyalty := by
  unfold entS; split <;> simp [Game.entH, EntR.allH_loyalty, EntR.compH, hH]


/-- THEOREM (306.5b/310.4b): a permanent spell resolving (leaving the stack in the loop) enters
with its printed loyalty and defense, whatever its counters were before -/
theorem enters_with_printed (g : Game) (t : Nat) (z : Zone) (y : GO) (hy : y ∈ (moveStackObj g t z).objs)
    (hi : y.p.id = g.fresh) (hv : Valid12 g) (hz : z = .battlefield)   -- R96: entering the battlefield (any other zone: a card with alternative sets gets its normal set, CovR96a.off_stack_normal)
    (hH : g.phyl.find? (·.1 == t) = none) (hcp : ∀ o, g.entCp o = 0) :   -- R9: no copy record (616.1c); no 702.150a Phyrexian life payment recorded (compleated changes it: KwEntHook.comp_loop)
    ∃ o ∈ g.objs, o.zone = .stack ∧ y.p.loyalty = o.p.loyP.getD o.p.loyalty ∧ y.p.defense = o.p.defP.getD o.p.defense := by
  subst hz
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hy
    rcases hy with ⟨hy, _⟩ | rfl
    · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
    · refine ⟨o, hm, hp.2, ?_, ?_⟩
      · simp only [stackMovedCard]
        rw [entCopyZ_none _ _ _ _ (hcp o), entS_loy _ _ _ _ (by rw [hp.1]; exact hH)]
        simp [entO]
      · simp only [stackMovedCard]
        rw [entCopyZ_none _ _ _ _ (hcp o), entS_def]
        simp [entO]

/-- THEOREM (306.5b): with printed loyalty L, it enters with exactly L loyalty counters -/
theorem pw_enters_with_L (g : Game) (t : Nat) (z : Zone) (y : GO) (hy : y ∈ (moveStackObj g t z).objs)
    (hi : y.p.id = g.fresh) (hv : Valid12 g) (hz : z = .battlefield) (L D : Nat) (hH : g.phyl.find? (·.1 == t) = none) (hcp : ∀ o, g.entCp o = 0)   -- R96: as enters_with_printed
    (hL : ∀ o ∈ g.objs, o.p.id = t → o.p.loyP = some L ∧ o.p.defP = some D) :
    y.p.loyalty = L ∧ y.p.defense = D := by
  subst hz
  unfold moveStackObj at hy; split at hy
  · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hy
    rcases hy with ⟨hy, _⟩ | rfl
    · exact absurd (hi ▸ hv.1 y hy) (Nat.lt_irrefl _)
    · obtain ⟨h1, h2⟩ := hL o hm hp.1
      simp only [stackMovedCard]
      rw [entCopyZ_none _ _ _ _ (hcp o), entS_loy _ _ _ _ (by rw [hp.1]; exact hH), entS_def]
      simp [entO, SB.Perm.printed, h1, h2]

/-- THEOREM (306.5c/120.3c, 310.4c/120.3h): damage to a planeswalker (not a creature) removes
that many loyalty counters and marks no damage; to a Siege, that many defense counters -/
theorem pw_damage_loyalty (n : Nat) (p : SB.Perm) (hp : p.pw = true) (hc : p.creatureOrBattle = false)
    (ht : p.ctype.testBit SB.CT.creature = false) :
    (hurt n p).loyalty = p.loyalty - n ∧ (hurt n p).damage = p.damage := by
  cases hs : p.siege <;> cases hb : p.battleNS <;> simp [hurt, damageMarks, hp, hc, hs, hb, ht]

theorem battle_damage_defense (n : Nat) (p : SB.Perm) (hs : p.siege = true) (ht : p.ctype.testBit SB.CT.creature = false) :
    (hurt n p).defense = p.defense - n ∧ (hurt n p).damage = p.damage := by
  simp [hurt, damageMarks, hs, ht]

/-! ## 310.9-310.12 battles

* 310.9a/310.12a the protector is chosen by a loop input (FIn.protect), accepted only for a Siege
  on the battlefield, naming a seated opponent of its controller (protect_ok)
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
    (h : atkTgtOK g prot n ap (.battle i) = true) : ∃ d, protNow g prot i = some d ∧ d ≠ ap ∧ d < n := by   -- W1c: protNow (704.5x/y)
  simp only [atkTgtOK, defOf, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, d, hd, ⟨hop, _⟩, hn⟩ := h
  refine ⟨d, hd, ?_, hn⟩
  rintro rfl
  simp at hop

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
    Gm.setPT (ptVeh base sab ds) (Gm.setPT (ptVeh base sab ds) g) = Gm.setPT (ptVeh base sab ds) g :=
  PTStatic.setPT_idem_of_dep _ (ptVeh_dep base sab ds) g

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

end CR.CardTypes

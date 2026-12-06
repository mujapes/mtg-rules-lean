import CR.GameMain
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
    ∀ o ∈ (bfView g).bf, o.aura = true → ∃ t, o.attached = some t ∧ o.attachOK = true ∧
      (∃ x ∈ (bfView g).bf, x.id = t) ∧ t ≠ o.id :=
  settled_auras _ ((no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is).2.2.1 hp).1

/-- THEOREM (303.4a/608.3): in the loop's resolution, a resolving Aura spell whose first
still-legal target is a permanent it may legally enchant enters attached to it. -/
theorem aura_spell_enters_attached (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG)
    (hx : isSpell x = true) (h : Nat) (hf : ts.find? ok = some (.obj h)) (o hh : GO)
    (ho : findBf s.g (s.g.fresh - 1) = some o) (ha : o.p.aura = true)
    (hbh : findBf s.g h = some hh) (hl : attachLegal o hh = true) (hn : o.p.attached ≠ some h) :
    ∃ y ∈ (auraRes ts ok x s).g.objs, y.p.id = o.p.id ∧ y.zone = .battlefield ∧ y.p.attached = some h := by
  have hid : o.p.id = s.g.fresh - 1 := by
    have := List.find?_some ho; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hr : auraRes ts ok x s = { s with g := attachG s.g o.p.id h } := by
    simp [auraRes, hx, hf, ho, ha]
  rw [hr]
  exact attach_does s.g o.p.id h o hh (hid ▸ ho) hbh hl hn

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
attached to itself. -/
theorem equip_rule_in_loop (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn)
    (hp : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    let g := (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
    ∀ o ∈ (bfView g).bf, o.aura = false → ∀ t, o.attached = some t →
      t ≠ o.id ∧ o.attachOK = true ∧ o.creatureOrBattle = false ∧ SB.present (bfView g) t = true := by
  intro g o ho ha t ht
  have hu := (settled_counters _ ((no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is).2.2.1 hp).1 o ho).2
  simp only [SB.unatt, ha, ht, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at hu
  refine ⟨?_, hu.1.1.2, hu.1.2, hu.2⟩
  have := hu.1.1.1; simpa using this

/-- THEOREM (301.5d): attaching never changes any object's controller (nor owner) -/
theorem attach_keeps_controllers (g : Game) (a t : Nat) :
    (attachG g a t).objs.map (fun o => (o.owner, o.p.ctrl)) = g.objs.map (fun o => (o.owner, o.p.ctrl)) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  unfold onObj; rw [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split <;> rfl

/-- THEOREM (301.5c): an Equipment that's also a creature can't become attached by an effect -/
theorem creature_equipment_cant_equip (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o)
    (hh : findBf g t = some h) (ha : o.p.aura = false) (hc : o.p.creatureOrBattle = true) :
    (EffI.attach a t).run g = g := attach_creature g a t o h ho hh ha hc

end CR.CardTypes

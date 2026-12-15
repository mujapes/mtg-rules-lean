import CR.SpellResolveLoop
/-!
# R101: permanent spells of each card type resolve onto the battlefield (302.2, 303.2, 306.2, 310.2),
sorceries are followed then go to the owner's graveyard (307.2): on the loop's `moveStackObj` / `effF`
-/
namespace CR.SplitR101a2
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- a spell leaving the stack to the battlefield enters under its controller, keeping its card types -/
theorem enters_typed (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hcp : g.entCp o = 0) :
    ∃ o' ∈ (moveStackObj g t .battlefield).objs, o'.zone = .battlefield ∧ o'.p.id = g.fresh ∧
      o'.p.ctrl = o.p.ctrl ∧ o'.p.ctype = o.p.ctype ∧ o'.p.pw = o.p.pw := by
  have hz : o.zone = .stack := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  unfold moveStackObj; rw [hf]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [entCopyZ_none _ _ _ _ hcp]) <;> simp [entS, entO, entCtl_none g o _, zctl, hz, SB.Perm.clrF, SB.Perm.setF, SB.Perm.printed]

/-- 302.2: a creature spell resolves onto the battlefield under its controller's control, a creature -/
theorem creature_resolves (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hcp : g.entCp o = 0) (hc : o.p.ctype.testBit SB.CT.creature = true) :
    ∃ o' ∈ (moveStackObj g t .battlefield).objs, o'.zone = .battlefield ∧ o'.p.ctrl = o.p.ctrl ∧
      o'.p.ctype.testBit SB.CT.creature = true := by
  obtain ⟨o', h1, h2, -, h4, h5, -⟩ := enters_typed g t o hf hcp; exact ⟨o', h1, h2, h4, h5 ▸ hc⟩

/-- 303.2: an enchantment spell resolves onto the battlefield under its controller's control -/
theorem enchantment_resolves (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hcp : g.entCp o = 0) (hc : o.p.ctype.testBit SB.CT.enchantment = true) :
    ∃ o' ∈ (moveStackObj g t .battlefield).objs, o'.zone = .battlefield ∧ o'.p.ctrl = o.p.ctrl ∧
      o'.p.ctype.testBit SB.CT.enchantment = true := by
  obtain ⟨o', h1, h2, -, h4, h5, -⟩ := enters_typed g t o hf hcp; exact ⟨o', h1, h2, h4, h5 ▸ hc⟩

/-- 306.2: a planeswalker spell resolves onto the battlefield under its controller's control -/
theorem planeswalker_resolves (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hcp : g.entCp o = 0) (hc : o.p.pw = true) :
    ∃ o' ∈ (moveStackObj g t .battlefield).objs, o'.zone = .battlefield ∧ o'.p.ctrl = o.p.ctrl ∧ o'.p.pw = true := by
  obtain ⟨o', h1, h2, -, h4, -, h6⟩ := enters_typed g t o hf hcp; exact ⟨o', h1, h2, h4, h6 ▸ hc⟩

/-- 310.2: a battle spell resolves onto the battlefield under its controller's control -/
theorem battle_resolves (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hcp : g.entCp o = 0) (hc : o.p.ctype.testBit SB.CT.battle = true) :
    ∃ o' ∈ (moveStackObj g t .battlefield).objs, o'.zone = .battlefield ∧ o'.p.ctrl = o.p.ctrl ∧
      o'.p.ctype.testBit SB.CT.battle = true := by
  obtain ⟨o', h1, h2, -, h4, h5, -⟩ := enters_typed g t o hf hcp; exact ⟨o', h1, h2, h4, h5 ▸ hc⟩

/-- 307.2: resolving a sorcery follows its effect first, then puts it away; put into a graveyard
it is in its owner's graveyard -/
theorem sorcery_resolves (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone) (x : Nat × Nat) (s : WG)
    (h : isSpell x = true) (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    effF tbl dest x s = leaveStack (sxoRun (effCC tbl x s)) x.1 (spellResolutionZone s.g x.1 (dest x.1)) ∧
    ∃ o' ∈ (moveStackObj g t .graveyard).objs, o'.zone = .graveyard ∧ o'.owner = o.owner :=
  ⟨SpellResolveLoop.effect_then_moved tbl dest x s h,
   let ⟨o', h1, h2, h3, _⟩ := SpellResolveLoop.to_owner_graveyard g t o hf; ⟨o', h1, h2, h3⟩⟩

end CR.SplitR101a2

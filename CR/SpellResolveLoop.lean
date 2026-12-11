import CR.GameValidStackP4
/-!
# 301.2, 302.2, 303.2, 306.2, 310.2, 304.2, 307.2 on the loop's resolution of a spell (R34)

The loop resolves a spell with `effF` (GameValidStackP4): first the spell's effect (`effCC`, its
rules text with the loop's copy/counter bookkeeping), then the spell leaves the stack to the zone the
card data names for it (`dest`; never the stack or outside the game, safeZ) through
`GameValidStackP3.moveStackObj`.
* 301.2/302.2/303.2/306.2/310.2: a permanent spell put onto the battlefield is controlled by the
  spell's controller (perm_under_controller)
* 304.2/307.2: an instant or sorcery's actions are followed, THEN it is put away (effect_then_moved);
  put into a graveyard it is in its owner's graveyard: controlled by nobody, held by its owner
  (to_owner_graveyard, 400.3/108.3)
-/
namespace CR.SpellResolveLoop
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (301.2, 302.2, 303.2, 306.2, 310.2): a spell that leaves the stack to the battlefield
enters as a new object under the control of the spell's controller -/
theorem perm_under_controller (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hc : g.entC o = none) :   -- W1c: no control-changing entry replacement (616.1b)
    ∃ o' ∈ (moveStackObj g t .battlefield).objs, o'.zone = .battlefield ∧ o'.p.id = g.fresh ∧ o'.p.ctrl = o.p.ctrl := by
  have hz : o.zone = .stack := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  unfold moveStackObj; rw [hf]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_, ?_⟩
  · simp [entO, SB.Perm.clrF, SB.Perm.setF, SB.Perm.printed]
  · simp [entO, entCtl_none g o _ hc, zctl, hz, SB.Perm.clrF, SB.Perm.setF, SB.Perm.printed]

/-- THEOREM (304.2, 307.2, 400.3): a spell put into a graveyard as it leaves the stack is held by its owner -/
theorem to_owner_graveyard (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ o' ∈ (moveStackObj g t .graveyard).objs, o'.zone = .graveyard ∧ o'.owner = o.owner ∧ o'.p.ctrl = o.owner := by
  unfold moveStackObj; rw [hf]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, ?_⟩
  simp [entO_ctrl, entCtl_nbf g o .graveyard (by decide), zctl, SB.Perm.clrF, SB.Perm.setF, SB.Perm.printed]

/-- THEOREM (304.2, 307.2, 608.2n): resolving a spell follows its effect first and then moves it -/
theorem effect_then_moved (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone) (x : Nat × Nat) (s : WG)
    (h : isSpell x = true) :
    effF tbl dest x s = leaveStack (sxoRun (effCC tbl x s)) x.1 (safeZ (dest x.1)) := by
  simp [effF, h]


/-- THEOREM (608.2m): a spell whose own effect already moved it off the stack while resolving is not
moved again afterwards (its effect was carried out in full, and the final move finds nothing) -/
theorem left_while_resolving (g : Game) (t : Nat) (z : Zone)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = none) :
    moveStackObj g t z = g := by
  unfold moveStackObj; rw [hf]

end CR.SpellResolveLoop

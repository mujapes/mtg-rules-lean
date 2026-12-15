import CR.KwR100b
import CR.AbilityWords
import CR.KwAddLoop
/-!
# W2 K03/K04/K22: what casting and activating are on the loop; X in costs; keyword costs; entwine

Quantified over every rules record, state and input.
-/
namespace CR.CovW2_K03c
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (701.5a, 601.2a): to cast a spell is to take it from the zone it is in, put it on the stack
and pay its costs: a cast that goes through (priority, timing and payment met) puts a new object (id
g.fresh) on top of the stack, logs the move from the card's zone to the stack, and the caster's pool
paid exactly the total cost -/
theorem cast_is (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) (o : GO) (p' : Mana)
    (hh : c.ps.holder = pl) (hf : findCast c.ps.s.g pl i = some o)
    (ht : mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hp : spellPay c pl i o (cost o.p.name) = some p') :
    (Gm.cast cost sorc m c pl i).ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack ∧
    Event.zone o.p.id c.ps.s.g.fresh o.zone .stack ∈ (Gm.cast cost sorc m c pl i).ps.s.g.evs ∧
    (Gm.cast cost sorc m c pl i).pools = c.pools.set pl p' ∧
    p'.total + (cost o.p.name).allMana.colored.total + ((cost o.p.name).allMana.generic + (cost o.p.name).allMana.snowS) = (c.pools.getD pl {}).total := by
  let recorded := recordCastColors c.ps.s.g (castPaymentColors c.ps.s.g (c.pools.getD pl {}) p') (toStack c.ps.s.g o (some pl))
  have e : Gm.cast cost sorc m c pl i =
      { ps := { c.ps with s := { c.ps.s with g := recorded, stack := (c.ps.s.g.fresh, 0) :: c.ps.s.stack }, passes := 0 },
        pools := c.pools.set pl p', snow := snowAfter c pl (cost o.p.name).snowS } := by
    unfold Gm.cast; rw [if_neg (by simp [hh]), hf]; simp only
    rw [if_neg (by simp [ht]), hp]
  rw [e]
  exact ⟨rfl, by simp [recorded, toStack], rfl, spellPay_conserves _ _ _ _ _ _ hp⟩

/-- THEOREM (701.2a): to activate an ability is to put it onto the stack and pay its costs; only the
object's controller (for a card in a hand or graveyard: its owner holding it) activates it: an
activation that changes anything was made by the priority holder who controls the source on the
battlefield, or holds the card in their hand or graveyard, and it added exactly one stack entry -/
theorem activate_is (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : activate abil m c pl src k cs ≠ c) :
    (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack ∧
    seatAllowed c.ps.s.g c.ps.holder pl = true ∧ ((∃ o, findBf c.ps.s.g src = some o ∧ o.p.ctrl = pl) ∨
      (findBf c.ps.s.g src = none ∧ ∃ o, findHG c.ps.s.g pl src = some o)) := by
  rcases act_one abil m c pl src k cs with e | e
  · exact absurd e h
  · exact ⟨e, AbilityWords.act_controller_is_activator abil m c pl src k cs h⟩

/-- THEOREM (118.4, 107.3): a cost with {X}: the cast input's total cost with X = x adds x generic mana for
each {X} of the card (Rules.xs) and changes nothing else of the cost -/
theorem x_in_cost (R : Rules) (nm x : Nat) :
    (costX R nm x nm).generic = (R.cost nm).generic + x * R.xs nm ∧ (costX R nm x nm).colored = (R.cost nm).colored ∧
    (∀ n, n ≠ nm → costX R nm x n = R.cost n) := by
  refine ⟨by simp [costX], by simp [costX], fun n h => by simp [costX, h]⟩

/-- THEOREM (702.1a): a "[keyword] cost" is the keyword's own variable cost: the cost the cast input offers
for a cost keyword instance (flag f, parameter p) is exactly the table's cost of that parameter, whatever
else the card costs -/
theorem keyword_cost (R : Rules) (o : GO) (f p : Nat) (r : CostKw) (hm : (f, p) ∈ o.p.kwp)
    (ht : ckTable f = some r) (hk : r.kind = .opt) :
    ∃ j : Nat, ((ckR R o).adds o.p.name)[j]? = some (r.cost p) := by
  obtain ⟨j, _, hj, _⟩ := KwR100a.opt_offered R o f p r hm ht hk
  exact ⟨j, hj⟩

/-- THEOREM (702.42b): if the entwine cost was paid, the spell follows the text of each mode in the order
written: when the card data's effect for the entwined (all-modes) mode is the printed modes in order,
the effect the loop resolves for the spell cast with that mode runs them one after the other -/
theorem entwine_order (R ctr cpy dest tgt legal X a) (s : FC) (i x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (allI : Nat) (modes : List EffI)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i allI x tg alt adds dv fd)).kicks ≠ s.kicks)
    (chs) (hch : chs.lookup s.cc.c.ps.s.g.fresh = some (allI, x, tg))
    (hE : R.effMX (s.cc.c.ps.s.g.fresh, 0) allI x adds = KwAddLoop.seqAll modes) (g : Game) :
    (effChosen R chs (fcstep R ctr cpy dest tgt legal X a s (.castC i allI x tg alt adds dv fd)).kicks (s.cc.c.ps.s.g.fresh, 0)).run g
      = modes.foldl (fun g e => e.run g) g := by
  rw [KwR100b.kicked_linked R ctr cpy dest tgt legal X a s i allI x tg alt adds dv fd o hd hf hne chs _ hch]
  simp only; rw [hE]; exact KwAddLoop.seqAll_run modes g

end CR.CovW2_K03c

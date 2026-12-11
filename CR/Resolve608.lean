import CR.GameSpell
/-!
# 608.2n / 608.3a / 608.3e-f: the end of a spell's resolution on the real game (R24)

`finishSpell` is the loop's last step of a spell's resolution (GameSpell). Facts over all games:
* 608.3a  a permanent spell becomes a permanent under the control of the SPELL's controller
          (finish_perm_ctrl): the controller on the stack, not the owner
* 608.2n  an instant or sorcery goes to its OWNER's graveyard (finish_gy_owner)
* 400.7   exactly one new object, one zone event, every other object untouched (finish_frame)
* 608.3f  a copy of a permanent spell becomes a token on the battlefield (R26, finish_copy) and ceases to
          exist once it leaves (704.5e, copy_leaves_ceases), i.e. it behaves as the token 608.3f
          says it becomes; the model marks it `copy`, not `token` (GAPS 321)
* 608.2b/n nothing on the stack with that id: nothing happens (finish_none)
-/
namespace CR.Resolve608
open CR CR.Gm

@[simp] theorem reborn_ctrl (q : SB.Perm) : q.reborn.ctrl = q.ctrl := by
  simp [SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

@[simp] theorem reborn_id (q : SB.Perm) : q.reborn.id = q.id := by
  simp [SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

theorem finish_none (perm : Nat → Bool) (g : Game) (i : Nat) (h : findStack g i = none) : finishSpell perm g i = g := by
  simp [finishSpell, h]

/-- the object that comes out of resolution -/
def outObj (g : Game) (o : GO) (z : Zone) : GO := { o with zone := z, token := o.token || (o.copy && z == .battlefield), p := ({ o.p with id := g.fresh, ctrl := zctl o z, ts := g.fresh }).reborn }

theorem finish_eq (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o) (hn : phyRow g i = none) (hm : impN g i o.p.name = 0) :
    finishSpell perm g i = moveTo g (outGO o (if perm o.p.name then .battlefield else .graveyard)) (if perm o.p.name then .battlefield else .graveyard) := by
  simp [finishSpell, hf, hn, hm]

theorem stack_of (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o) : o ∈ g.objs ∧ o.p.id = i ∧ o.zone = .stack := by
  have ⟨hm, hp⟩ := find_mem _ _ _ hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-- 608.3a: the permanent is controlled by the spell's controller -/
theorem finish_perm_ctrl (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o) (hn : phyRow g i = none) (hm : impN g i o.p.name = 0)
    (hp : perm o.p.name = true) :
    outObj g o .battlefield ∈ (finishSpell perm g i).objs ∧ (outObj g o .battlefield).p.ctrl = o.p.ctrl ∧
    (outObj g o .battlefield).zone = .battlefield := by
  have hs := (stack_of g i o hf).2.2
  rw [finish_eq perm g i o hf hn hm]; simp only [hp, if_true]
  refine ⟨by simp only [moveTo]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_, rfl⟩
  simp [outObj, zctl, hs]

/-- 608.2n: an instant or sorcery goes to its owner's graveyard (whoever controlled the spell) -/
theorem finish_gy_owner (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o) (hn : phyRow g i = none) (hm : impN g i o.p.name = 0)
    (hp : perm o.p.name = false) :
    outObj g o .graveyard ∈ (finishSpell perm g i).objs ∧ (outObj g o .graveyard).p.ctrl = o.owner ∧
    holderOf (outObj g o .graveyard) = o.owner ∧ (outObj g o .graveyard).owner = o.owner := by
  rw [finish_eq perm g i o hf hn hm]; simp only [hp]
  refine ⟨by simp only [moveTo]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp [outObj, zctl], by simp [holderOf, outObj], rfl⟩

/-- 400.7: one new object with the next id; every other object stays; exactly one zone event -/
theorem finish_frame (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o) (hn : phyRow g i = none) (hm : impN g i o.p.name = 0) :
    (finishSpell perm g i).fresh = g.fresh + 1 ∧
    (finishSpell perm g i).evs = g.evs ++ [.zone i g.fresh .stack (if perm o.p.name then .battlefield else .graveyard)] ∧
    ∀ x ∈ g.objs, x.p.id ≠ i → x ∈ (finishSpell perm g i).objs := by
  have ⟨_, hid, hs⟩ := stack_of g i o hf
  rw [finish_eq perm g i o hf hn hm]
  refine ⟨rfl, by simp [moveTo, outGO, hid, hs], ?_⟩
  intro x hx hne; simp only [moveTo, outGO, List.mem_append, List.mem_filter]
  exact Or.inl ⟨hx, by rw [hid]; simpa using hne⟩

/-- 608.3f (R26, GAPS 321): a resolving copy of a permanent spell becomes a token on the
battlefield (and keeps being a copy); it does not cease there -/
theorem finish_copy (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o)
    (hp : perm o.p.name = true) :
    (outObj g o .battlefield).copy = o.copy ∧ (outObj g o .battlefield).token = (o.token || o.copy) ∧
    ceases (outObj g o .battlefield) = false := by
  refine ⟨rfl, by simp [outObj], ?_⟩; simp [ceases, outObj]

/-- 608.3f + 704.5d/e: once that permanent goes anywhere but the battlefield or the stack, it ceases
to exist, exactly as a token would -/
theorem copy_leaves_ceases (x : GO) (hc : x.copy = true ∨ x.token = true) (z : Zone) (hz : z ≠ .battlefield)
    (hs : z ≠ .stack) (hp : z ≠ .phased) : ceases { x with zone := z } = true := by
  rcases hc with h | h <;> simp [ceases, h, hz, hs, hp]

end CR.Resolve608

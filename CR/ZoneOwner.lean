import CR.GameValidStack
/-!
# 400.3 / 110.2 / 111.2 / 707.10: owners and controllers across zone changes

* 400.3  a card that goes to a library, hand or graveyard goes to its OWNER's; all hidden/public
         zone lookups (hand, library, graveyard, exile, command) go by owner (Game.holderOf);
         outside the battlefield and the stack its controller is its owner
* 110.2  entering the battlefield/stack keeps the controller that put it there
* 111.2  a token is owned by the player it is created under
* 707.10 a spell copy is owned by the player who controls it
Before 12-06 07:5x the engine kept the old controller on zone changes (a stolen creature
that died went to the thief's graveyard) and left every token owned by player 0.
-/
namespace CR.ZoneOwner
open CR CR.Gm

/-- THEOREM (400.3): a permanent that dies by SBA is afterwards controlled by its owner,
so it is in its owner's graveyard (or wherever a replacement sent it) -/
theorem sba_death_owner (V : SB.G) (o o' : GO) (hb : onBf o = true) (hd : SB.dies V o.p = true) (hrg : V.dout o.p.id = 0)
    (h : Gm.act V o = some o') : o'.p.ctrl = o.owner ∧ o'.owner = o.owner := by
  simp [Gm.act, hb, hd, hrg] at h; subst h; exact ⟨rfl, rfl⟩

/-- THEOREM (400.3): a move to a non-battlefield, non-stack zone hands the object back to its owner -/
theorem moveTo_owner (g : Game) (o : GO) (z : Zone) (hz : z ≠ .battlefield) (hs : z ≠ .stack) :
    ∃ x ∈ (moveTo g o z).objs, x.zone = z ∧ x.p.ctrl = o.owner ∧ x.p.id = g.fresh := by
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_, rfl⟩
  have : (z == .battlefield || z == .stack) = false := by simp [hz, hs]
  simp [zctl, this, SB.Perm.setF]

/-- THEOREM (110.2 / 608.3): a permanent spell enters under the control of the spell's controller -/
theorem moveTo_bf_keeps (g : Game) (o : GO) (hs : o.zone = .stack) :
    ∃ x ∈ (moveTo g o .battlefield).objs, x.p.ctrl = o.p.ctrl := by
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  simp [SB.Perm.setF, hs]

/-- THEOREM (110.2a): a card put onto the battlefield from anywhere but the stack comes in under its owner -/
theorem moveTo_bf_owner (g : Game) (o : GO) (hb : o.zone ≠ .battlefield) (hs : o.zone ≠ .stack) :
    ∃ x ∈ (moveTo g o .battlefield).objs, x.p.ctrl = o.owner := by
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  have : (o.zone == .battlefield || o.zone == .stack) = false := by simp [hb, hs]
  simp [SB.Perm.setF, zctl, this]

/-- THEOREM (400.3): hands, libraries, graveyards, exile and the command zone are the owner's:
whoever controlled the object before, only its owner finds it there -/
theorem holder_off (o : GO) (hb : o.zone ≠ .battlefield) (hs : o.zone ≠ .stack) : holderOf o = o.owner := by
  have : (o.zone == .battlefield || o.zone == .stack) = false := by simp [hb, hs]
  simp [holderOf, this]

/-- THEOREM (111.2): a created token is owned by the player it is created under -/
theorem token_owner (g : Game) (p : SB.Perm) :
    ∃ x ∈ (create g p).objs, x.token = true ∧ x.owner = p.ctrl :=
  ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩


/-- THEOREM (707.10): a copy made while resolving is owned and controlled by the copying spell's or
ability's controller -/
theorem copy_by_copier (s : WG) (t v : Nat) (o : GO)
    (hc : GameValidStack.stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (GameValidStack.copyWG s t (some v)).g.objs, x.copy = true ∧ x.owner = v ∧ x.p.ctrl = v := by
  unfold GameValidStack.copyWG; rw [if_neg (by simp [hc]), GameValidStack.copySource_live, hf]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl⟩


theorem setF_has (p : SB.Perm) (k : Nat) : (p.setF k).has k = true := by
  simp [Nat.testBit_or, Nat.testBit_two_pow_self]

/-- THEOREM (302.6 / 400.7): an object an effect moves (return, reanimate, mill, discard, draw) is a
new object with summoning sickness -/
theorem firstTo_sick (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO) (r : List GO × Event), firstTo q z f l = some r → ∃ x ∈ r.1, x.p.id = f ∧ x.p.has SB.Flag.sick = true
  | [], r, h => by simp [firstTo] at h
  | o :: os, r, h => by
    simp only [firstTo] at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self .., rfl, setF_has _ _⟩
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x, hx, e⟩ := firstTo_sick q z f os r' hr'
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- THEOREM (302.6): a permanent blinked or moved by an effect (moveBf) arrives as a new, sick object -/
theorem moveBf_sick (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    ∃ x ∈ (moveBf g t z).objs, x.p.id = g.fresh ∧ x.zone = z ∧ x.p.has SB.Flag.sick = true := by
  unfold moveBf; rw [hf]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp, rfl, setF_has _ _⟩

end CR.ZoneOwner

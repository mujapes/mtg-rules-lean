import CR.GameActivate
/-!
# W0 K03: activation gates of the machine's `activate` (summoning sickness, sorcery timing, loyalty timing)
-/
namespace CR.CovW0_K03
open CR CR.Gm

theorem act_gate (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hg : mayCast (a.sorc || a.loy.isSome) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true →
      ((a.tapC && !tapOK o) || (a.untapC && !untapOK o)) = true) :
    activate abil m c pl src k cs = c := by
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · rename_i hm
      have h1 := hg (by simpa using hm)
      rw [if_pos (by simp only [Bool.or_eq_true] at h1 ⊢; rcases h1 with h1 | h1 <;> simp [h1])]

/-- THEOREM (602.5a): a creature's {T} ability can't be activated while it is summoning sick
(it has not been controlled continuously since the turn began) unless it has haste -/
theorem sick_no_tap (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (ht : a.tapC = true) (hcr : o.p.isCreature = true) (hs : o.p.has SB.Flag.sick = true)
    (hh : o.p.has SB.Flag.haste = false) : activate abil m c pl src k cs = c :=
  act_gate abil m c pl src k cs o a hf hc ha (fun _ => by simp only [tapOK, hcr, hs, hh, ht]; simp)

/-- THEOREM (602.5d): an "activate only as a sorcery" ability can't be activated outside its
controller's main phase with an empty stack -/
theorem sorcery_only (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hs : a.sorc = true) (ht : (m && (seatAllowed c.ps.s.g c.ps.active pl) && c.ps.s.stack.isEmpty) = false) :
    activate abil m c pl src k cs = c :=
  act_gate abil m c pl src k cs o a hf hc ha (fun h => by simp [mayCast, hs] at h; simp_all)

/-- THEOREM (113.5): a loyalty ability can be activated only at sorcery timing: in its
controller's main phase with an empty stack -/
theorem loyalty_timing (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hl : a.loy.isSome = true) (ht : (m && (seatAllowed c.ps.s.g c.ps.active pl) && c.ps.s.stack.isEmpty) = false) :
    activate abil m c pl src k cs = c :=
  act_gate abil m c pl src k cs o a hf hc ha (fun h => by simp [mayCast, hl] at h; simp_all)
end CR.CovW0_K03

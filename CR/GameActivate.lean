import CR.CastFrom
import CR.GameTap
/-!
# 602 activated abilities on the game: costs with {T}, 302.6 summoning sickness, stack entry

* 602.1/602.2 the ability goes on the stack as (source id, ability index); it is not a card,
         so no object moves (unlike casting)
* 602.2b/601.2h costs: mana (pay) and {T} (tap the source: an untapped permanent)
* 302.6  a creature's {T} ability can't be activated unless its controller has controlled it
         continuously since their most recent turn began (Flag.sick) — haste 702.10 overrides
* 602.5d sorcery-speed abilities ("activate only as a sorcery") use 307.1 timing
* 117.1b only the priority holder activates; 117.3c they keep priority
-/
namespace CR.Gm
open CR

structure Ab where
  mana  : Cost
  tapC  : Bool := false        -- {T} in the cost
  sorc  : Bool := false        -- activate only as a sorcery
  crew  : Option Nat := none   -- 702.122a crew N: tap other untapped creatures you control, total power ≥ N
  perTurn : Option Nat := none -- 602.5b: "activate only once/N times each turn"

def tapOK (o : GO) : Bool :=
  !o.p.tapped && (!o.p.isCreature || !o.p.has SB.Flag.sick || o.p.has SB.Flag.haste)

/-- tap each listed permanent in turn -/
def tapAll (g : Game) : List Nat → Game
  | [] => g
  | i :: is => tapAll (setTap g i true) is

/-- power of permanent i on the battlefield (0 if none) -/
def powOf (g : Game) (i : Nat) : Nat := ((findBf g i).map (·.p.power)).getD 0

/-- 702.122a: cs pays "crew n" of src for pl: distinct other untapped creatures pl controls, total
power n or greater (summoning-sick creatures may crew: no {T} symbol, 302.6) -/
def crewOK (g : Game) (pl src n : Nat) (cs : List Nat) : Bool :=
  decide cs.Nodup && cs.all (fun i => i != src && (findBf g i).any fun o => o.p.ctrl == pl && o.p.isCreature && !o.p.tapped) &&
    decide (n ≤ (cs.map (powOf g)).sum)

/-- the creatures an activation taps for its crew cost (none if the ability has no crew cost) -/
def crewCs (a : Ab) (cs : List Nat) : List Nat := if a.crew.isSome then cs else []

def activate (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat) (cs : List Nat := []) : CS :=
  if c.ps.holder ≠ pl then c else
  match findBf c.ps.s.g src with
  | none => c
  | some o =>
    if o.p.ctrl ≠ pl then c else
    match (abil o)[k]? with
    | none => c
    | some a =>
      if !mayCast a.sorc m (pl == c.ps.active) c.ps.s.stack.isEmpty then c else
      if (a.tapC && !tapOK o) || !(a.crew.all fun n => crewOK c.ps.s.g pl src n cs) then c else
      match pay (c.pools.getD pl {}) a.mana with
      | none => c
      | some p' =>
        let g1 := tapAll (if a.tapC then setTap c.ps.s.g src true else c.ps.s.g) (crewCs a cs)
        { ps := { c.ps with s := { c.ps.s with g := g1, stack := (src, 2 * k + 1) :: c.ps.s.stack }, passes := 0 },
          pools := c.pools.set pl p' }

/-! ## Theorems (all states, all abilities) -/

theorem act_priority (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : c.ps.holder ≠ pl) : activate abil m c pl src k cs = c := by
  unfold activate; rw [if_pos h]

/-- 302.6: a summoning-sick creature without haste can't use a {T} ability -/
theorem act_sick (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (ht : a.tapC = true) (hcr : o.p.isCreature = true) (hs : o.p.has SB.Flag.sick = true)
    (hh : o.p.has SB.Flag.haste = false) : activate abil m c pl src k cs = c := by
  unfold activate; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · have : (a.tapC && !tapOK o) = true := by simp only [SB.Perm.has] at hs hh; simp [tapOK, ht, hcr, hs, hh]
      rw [if_pos (by rw [this]; rfl)]

/-- a tapped permanent can't pay {T} -/
theorem act_tapped (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (ht : a.tapC = true) (htp : o.p.tapped = true) : activate abil m c pl src k cs = c := by
  unfold activate; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · have : (a.tapC && !tapOK o) = true := by simp [tapOK, ht, htp]
      rw [if_pos (by rw [this]; rfl)]

/-- only the controller activates -/
theorem act_controller (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl ≠ pl) : activate abil m c pl src k cs = c := by
  unfold activate; split
  · rfl
  · rw [hf]; simp [hc]

/-- 602.2: an activation adds exactly one stack entry and no object (ids kept) -/
theorem act_one (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    activate abil m c pl src k cs = c ∨ (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack := by
  unfold activate; split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · exact Or.inr rfl

/-! ## 605 mana abilities: no stack, immediate -/

def _root_.CR.Mana.add (a b : Mana) : Mana :=
  { w := a.w + b.w, u := a.u + b.u, b := a.b + b.b, r := a.r + b.r, g := a.g + b.g, c := a.c + b.c }

structure MAb where
  tapC : Bool := true
  out  : Mana

/-- 605.3a/b: activated while the player has priority (or is paying a cost: `paying`);
it doesn't go on the stack and resolves immediately: the mana goes to the pool. -/
def activateMana (mab : GO → List MAb) (paying : Bool) (c : CS) (pl src k : Nat) : CS :=
  if c.ps.holder ≠ pl && !paying then c else
  match findBf c.ps.s.g src with
  | none => c
  | some o =>
    if o.p.ctrl ≠ pl then c else
    match (mab o)[k]? with
    | none => c
    | some a =>
      if a.tapC && !tapOK o then c else
      let g1 := if a.tapC then setTap c.ps.s.g src true else c.ps.s.g
      { ps := { c.ps with s := { c.ps.s with g := g1 } },
        pools := c.pools.set pl ((c.pools.getD pl {}).add a.out) }

/-- 605.3b: a mana ability never touches the stack, nor who has priority -/
theorem mana_no_stack (mab paying) (c : CS) (pl src k : Nat) :
    (activateMana mab paying c pl src k).ps.s.stack = c.ps.s.stack ∧
    (activateMana mab paying c pl src k).ps.holder = c.ps.holder := by
  unfold activateMana; split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩

/-- 302.6 applies to mana abilities too: a sick creature without haste can't tap for mana -/
theorem mana_sick (mab paying) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (mab o)[k]? = some a)
    (ht : a.tapC = true) (hcr : o.p.isCreature = true) (hs : o.p.has SB.Flag.sick = true)
    (hh : o.p.has SB.Flag.haste = false) : activateMana mab paying c pl src k = c := by
  unfold activateMana; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    have : (a.tapC && !tapOK o) = true := by simp only [SB.Perm.has] at hs hh; simp [tapOK, ht, hcr, hs, hh]
    rw [if_pos this]

end CR.Gm

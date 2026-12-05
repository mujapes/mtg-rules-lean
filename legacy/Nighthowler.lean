/-! XMage PowerToughnessCalculationAfterCombatDamageTest (704.3: SBAs are checked simultaneously).
Nighthowler is 0/0 +X/+X, X = creature cards in all graveyards (2 Silvercoat Lions -> 2/2).
Pain Seer 2/2 blocks it; each takes 2. XMage: BOTH die.
A one-at-a-time SBA check that kills Pain Seer first would make X = 3 and Nighthowler (2 damage,
toughness 3) survive. Proved: the simultaneous check matches XMage, the sequential one doesn't. -/

structure C where
  dmg : Nat
  base : Nat
  cda : Bool       -- toughness counts creature cards in graveyards
  dead : Bool := false

def tough (gy : Nat) (c : C) : Nat := c.base + (if c.cda then gy else 0)
def lethal (gy : Nat) (c : C) : Bool := !c.dead && c.dmg ≥ tough gy c

-- 704.3: decide every death against one state, then apply all
def sbaSim (gy : Nat) (cs : List C) : List C :=
  cs.map fun c => if lethal gy c then { c with dead := true } else c

-- wrong model: kill the first lethal one, add it to the graveyard, re-evaluate
def sbaSeq : Nat → Nat → List C → List C
  | 0, _, cs => cs
  | n+1, gy, cs =>
    match cs.findIdx? (lethal gy) with
    | none => cs
    | some i => sbaSeq n (gy + 1) (cs.modify i fun c => { c with dead := true })

def seer : C := { dmg := 2, base := 2, cda := false }
def howler : C := { dmg := 2, base := 0, cda := true }

theorem nighthowler_sim : (sbaSim 2 [seer, howler]).map (·.dead) = [true, true] := by decide
theorem nighthowler_seq_wrong : (sbaSeq 4 2 [seer, howler]).map (·.dead) = [true, false] := by decide

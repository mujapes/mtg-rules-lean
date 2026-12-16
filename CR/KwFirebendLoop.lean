import CR.GameCast
import CR.GameValidAllP4
/-!
# CR 702.189a firebending (R42, GAPS 338 (2))
"Whenever this creature attacks, add N {R}. This mana doesn't empty from your mana pool until end
of combat." Model: CS.fireK seat = red mana in seat's pool kept until end of combat (capped by
the red still there, like snowIn: payments spend unkept mana first, OWN CALL as HOLES R23-1).
`emptyF` is the 500.5 step-end emptying with the exception; R43: the loop (fcstep) empties with emptyPoolsK (keepK ..) = this rule.
-/
namespace CR.Gm
open CR

/-- 702.189a: add n {R} to seat pl's pool, marked kept until end of combat -/
def fireAdd (c : CS) (pl n : Nat) : CS :=
  { c with pools := c.pools.set pl { c.pools.getD pl {} with r := (c.pools.getD pl {}).r + n },
           fireK := fun q => if q = pl then c.fireK q + n else c.fireK q }

/-- the kept red of seat q still in the pool -/
def fireIn (c : CS) (q : Nat) : Nat := min (c.fireK q) (c.pools.getD q {}).r

/-- 500.5 + 702.189a: a step or phase ends; inCombat = it is a combat step before end of combat
(the end of combat step's own end empties everything) -/
def emptyF (c : CS) (inCombat : Bool) : CS :=
  if inCombat then { c with pools := (List.range c.pools.length).map (fun q => ({ r := fireIn c q } : Mana)), fireK := fun q => fireIn c q }
  else { c with pools := c.pools.map (fun _ => {}), fireK := fun _ => 0 }

/-- 500.5: outside combat (and at the end of combat) every pool empties, kept mana included -/
theorem emptyF_all (c : CS) : ∀ m ∈ (emptyF c false).pools, m = {} := by
  intro m hm; simp [emptyF] at hm; obtain ⟨_, _, rfl⟩ := hm; rfl

/-- 702.189a: within combat exactly the kept red stays in each pool -/
theorem emptyF_keep (c : CS) (q : Nat) (hq : q < c.pools.length) :
    (emptyF c true).pools.getD q {} = { r := fireIn c q } := by
  simp [emptyF, hq]

/-- no firebending mana: the combat-step emptying is the plain 500.5 one -/
theorem emptyF_nofire (c : CS) (h : ∀ q, c.fireK q = 0) : ∀ m ∈ (emptyF c true).pools, m = {} := by
  intro m hm; simp only [emptyF, ↓reduceIte, List.mem_map] at hm; obtain ⟨q, _, rfl⟩ := hm
  simp [fireIn, h]

/-- the pool count is unchanged -/
theorem emptyF_len (c : CS) (b : Bool) : (emptyF c b).pools.length = c.pools.length := by
  cases b <;> simp [emptyF]

/-- 702.189a: firebending n adds n red to the pool, all of it kept -/
theorem fireAdd_in (c : CS) (pl n : Nat) (hp : pl < c.pools.length) (hk : c.fireK pl ≤ (c.pools.getD pl {}).r) :
    fireIn (fireAdd c pl n) pl = fireIn c pl + n := by
  simp [fireIn, fireAdd, hp]

end CR.Gm

namespace CR.Gm
open CR CR.GameValidAll
/-- THEOREM 702.189a on the loop: when a combat step before end of combat ends, fcstep's emptying
(emptyPoolsK/keepK) leaves exactly the kept red in each pool, as emptyF -/
theorem loop_keep (c : CS) (q : Nat) (hq : q < c.pools.length) :
    (emptyPoolsK (keepK true c) c.pools).getD q {} = (emptyF c true).pools.getD q {} := by
  rw [emptyF_keep c q hq]
  simp only [emptyPoolsK, keepK, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, hq,
    List.getElem?_eq_getElem, Option.map_some, Option.getD_some]
  simp [fireIn, List.getElem?_eq_getElem hq]

/-- THEOREM 500.4 on the loop: any other step end (incl. end of combat) empties every pool -/
theorem loop_empty (c : CS) : ∀ m ∈ emptyPoolsK (keepK false c) c.pools, m = {} := by
  intro m hm; simp only [emptyPoolsK, keepK, Bool.false_eq_true, ↓reduceIte, List.mem_mapIdx] at hm
  obtain ⟨_, _, rfl⟩ := hm; rfl
/-- The combat phase has ended even when its last step was skipped. -/
theorem combat_exit_empties_fire_mana (source : Step) (c : CS) :
    emptyPoolsK (keepKOnAdvance source .main2 c) c.pools = emptyPools c.pools := by
  rw [show keepKOnAdvance source .main2 c = (fun _ => 0) by simp [keepKOnAdvance, inCombatS] <;> rfl]
  exact emptyPoolsK_default _

theorem new_combat_has_no_previous_fire_mana (source : Step) (c : CS) :
    emptyPoolsK (keepKOnAdvance source .beginCombat c) c.pools = emptyPools c.pools := by
  rw [show keepKOnAdvance source .beginCombat c = (fun _ => 0) by simp [keepKOnAdvance, inCombatS] <;> rfl]
  exact emptyPoolsK_default _

theorem entering_end_combat_keeps_fire_mana (c : CS) :
    keepKOnAdvance .damage .endCombat c = keepK true c := rfl

end CR.Gm

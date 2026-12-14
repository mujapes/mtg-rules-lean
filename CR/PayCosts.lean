import CR.GameValidP3
/-!
# 118.3, 118.3a: paying costs on the loop (R34)

The loop pays mana through `GameCast.payS` / `Casting.pay` (601.2h): colored symbols exactly, then
generic and {S} from what is left.

* 118.3: a cost can't be paid without the resources to pay it fully: a pool with less mana than the
  cost pays nothing (`pay_short`), and a cast whose cost can't be paid changes nothing on the loop
  (`cast_input_unpaid`, no cost part is paid either); a payment that goes through had the mana (`pay_had`)
* 118.3a: paying mana removes the indicated mana from the pool, nothing else (`pay_removes`); players can
  always pay 0 mana: the empty cost is paid and leaves the pool as it was (`pay_zero`, `payS_zero`)
-/
namespace CR.PayCosts
open CR CR.Gm CR.GameValid

/-- THEOREM (118.3a): paying a cost of 0 mana always succeeds and leaves the pool unchanged -/
theorem pay_zero (pool : Mana) : pay pool { colored := {}, generic := 0 } = some pool := by
  unfold pay; simp [Mana.total, spend, ofList]

/-- THEOREM (118.3a): the same on the loop's payment, for every player and state -/
theorem payS_zero (c : CS) (pl : Nat) : payS c pl { colored := {}, generic := 0 } = some (c.pools.getD pl {}) := by
  unfold payS; simp only [Nat.zero_le, if_true]; exact pay_zero _

/-- THEOREM (118.3a): a payment removes exactly the cost's mana from the pool -/
theorem pay_removes (pool : Mana) (k : Cost) (p : Mana) (h : pay pool k = some p) :
    p.total + (k.colored.total + k.generic + k.snowS) = pool.total := by
  have := pay_conserves pool k p h; omega

/-- THEOREM (118.3): a payment that goes through had at least the cost's mana available -/
theorem pay_had (pool : Mana) (k : Cost) (p : Mana) (h : pay pool k = some p) :
    k.colored.total + k.generic + k.snowS ≤ pool.total := by
  have := pay_removes pool k p h; omega

/-- THEOREM (118.3): with less mana than the cost, nothing is paid -/
theorem pay_short (pool : Mana) (k : Cost) (h : pool.total < k.colored.total + k.generic + k.snowS) :
    pay pool k = none := by
  cases e : pay pool k with
  | none => rfl
  | some p => have := pay_had pool k p e; omega

/-- THEOREM (118.3, 601.2h): a cast from hand whose cost the caster can't pay changes nothing on the loop -/
theorem cast_input_unpaid (R : Rules) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o) (hp : payS c pl (R.cost o.p.name).allMana = none) :
    (Move.cast pl i).apply R c = c := by
  rw [Move.apply_cast]; split
  · rfl
  · rw [cast_unpaid _ _ _ c pl i o hf hp]; simp [xsCast]


/-- THEOREM (601.2h, 118.3a): a cast input debits only the caster's own mana pool -/
theorem cast_pays_own (R : Rules) (c : CS) (pl i q : Nat) (hq : q ≠ pl) :
    ((Move.cast pl i).apply R c).pools[q]? = c.pools[q]? := by
  rw [Move.apply_cast]; split
  · rfl
  · have e : ∀ d, (xsCast R pl c d).pools = d.pools := fun d =>
      xsCast_cases (fun x => x.pools = d.pools) R pl c d rfl (fun _ _ _ => rfl)
    rw [e]; unfold Gm.cast
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · simp [List.getElem?_set, Ne.symm hq]

theorem actBf_pools (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k q : Nat) (cs : List Nat) (o : GO) (hq : q ≠ pl) :
    (actBf abil m c pl src k cs o).pools[q]? = c.pools[q]? := by
  have hs : ∀ p', (c.pools.set pl p')[q]? = c.pools[q]? := fun p' => by simp [List.getElem?_set, Ne.symm hq]
  unfold actBf
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact hs _

theorem activate_pools (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k q : Nat) (cs : List Nat) (hq : q ≠ pl) :
    (activate abil m c pl src k cs).pools[q]? = c.pools[q]? := by
  unfold activate
  split
  · rfl
  · split
    · rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
      simp [List.getElem?_set, Ne.symm hq]
    · exact actBf_pools abil m c pl src k q cs _ hq

/-- THEOREM (602.1a): an activation cost is paid by the player activating it: no other player's mana pool changes -/
theorem act_pays_own (R : Rules) (c : CS) (pl src k q : Nat) (cs : List Nat) (hq : q ≠ pl) :
    ((Move.act pl src k cs).apply R c).pools[q]? = c.pools[q]? :=
  activate_pools _ _ c pl src k q cs hq

end CR.PayCosts

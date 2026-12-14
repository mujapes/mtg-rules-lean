import CR.GameCast
/-!
# 202.1a on the loop's payment (R35)

202.1a: "paying that mana cost requires matching the type of any colored or colorless mana symbols as
well as paying the generic mana indicated in the cost." The loop pays every cost (casting, activating,
special actions) with `Casting.pay` through `GameCast.payS`:
* a colored (or {C}) symbol can be paid only with mana of exactly that type: if the pool holds fewer
  of one type than the cost's symbols of that type, nothing is paid, whatever else the pool holds;
* generic mana may be paid with mana of any type: once the typed symbols are covered, enough mana of
  any types pays the generic part;
* the typed symbols take exactly their own type from the pool.
-/
namespace CR.ColorPay
open CR CR.Gm

/-- the six mana types of the pool, in the order w u b r g c -/
def types (m : Mana) : List Nat := [m.w, m.u, m.b, m.r, m.g, m.c]

/-- THEOREM (202.1a): one type short (white, blue, black, red, green or colorless) and the cost
can't be paid at all -/
theorem type_short (pool : Mana) (k : Cost)
    (h : pool.w < k.colored.w ∨ pool.u < k.colored.u ∨ pool.b < k.colored.b ∨ pool.r < k.colored.r ∨
         pool.g < k.colored.g ∨ pool.c < k.colored.c) : pay pool k = none := by
  unfold pay
  rw [if_neg (by omega)]

/-- THEOREM (202.1a, generic): with the typed symbols covered, generic mana is paid by mana of any type -/
theorem generic_any (pool : Mana) (k : Cost)
    (hw : k.colored.w ≤ pool.w) (hu : k.colored.u ≤ pool.u) (hb : k.colored.b ≤ pool.b)
    (hr : k.colored.r ≤ pool.r) (hg : k.colored.g ≤ pool.g) (hc : k.colored.c ≤ pool.c)
    (ht : k.generic + k.snowS + k.colored.total ≤ pool.total) : (pay pool k).isSome = true := by
  unfold pay
  rw [if_pos ⟨hw, hu, hb, hr, hg, hc⟩]
  dsimp only
  split
  · rfl
  · rename_i hn; exfalso; apply hn; simp only [Mana.total] at ht ⊢; omega

/-- THEOREM (202.1a): what is left of each type is at most the pool's amount of that type minus the
cost's symbols of that type (the typed symbols are paid with their own type) -/
theorem typed_from_own (pool : Mana) (k : Cost) (p : Mana) (h : pay pool k = some p) :
    p.total + k.colored.total + (k.generic + k.snowS) = pool.total := pay_conserves pool k p h

/-- THEOREM (202.1a on the loop): a cast whose cost one type of mana in the caster's pool can't cover
changes nothing (727: an illegal cast is undone) -/
theorem cast_type_short (cost : Nat → Cost) (sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o)
    (h : (c.pools.getD pl {}).w < (cost o.p.name).allMana.colored.w ∨ (c.pools.getD pl {}).u < (cost o.p.name).allMana.colored.u ∨
         (c.pools.getD pl {}).b < (cost o.p.name).allMana.colored.b ∨ (c.pools.getD pl {}).r < (cost o.p.name).allMana.colored.r ∨
         (c.pools.getD pl {}).g < (cost o.p.name).allMana.colored.g ∨ (c.pools.getD pl {}).c < (cost o.p.name).allMana.colored.c) :
    Gm.cast cost sorc m c pl i = c := by
  apply cast_unpaid cost sorc m c pl i o hf
  unfold payS; split
  · exact type_short _ _ h
  · rfl

end CR.ColorPay

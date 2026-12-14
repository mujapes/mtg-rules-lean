import CR.GameValidP3
/-!
# 107.4h / 106.11 / 205.4g: snow mana in the loop's pools (R23, GAPS 314)

R23 hub edit: `CS.snow` records per seat how much pool mana came from snow sources; `snowIn c pl`
reads it capped by the pool (payments spend non-snow mana first: OWN CALL HOLES R23-1), and
`activateMana` (the loop's only way to add mana) adds the produced amount when the source has the
snow supertype (Perm.sup bit Sup.snow), after capping the old record. {S} ("one mana from a snow
source", 107.4h) is payable n times iff `n ≤ snowIn`.
-/
namespace CR.SnowPool
open CR CR.Gm

/-- 107.4h: {S}×n can be paid from pl's pool -/
def snowPayable (c : CS) (pl n : Nat) : Bool := decide (n ≤ snowIn c pl)

theorem snowIn_le (c : CS) (pl : Nat) : snowIn c pl ≤ (c.pools.getD pl {}).total := Nat.min_le_right _ _

/-- 500.4: an empty pool holds no snow mana, whatever was recorded -/
theorem snowIn_empty (c : CS) (pl : Nat) (h : (c.pools.getD pl {}).total = 0) : snowIn c pl = 0 := by
  have := snowIn_le c pl; omega

theorem total_add (a b : Mana) : (a.add b).total = a.total + b.total := by
  cases a; cases b; simp only [Mana.add, Mana.total]; omega

/-- the successful branch of activateMana, spelled out -/
theorem activateMana_ok (mab paying) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hp : (seatAllowed c.ps.s.g c.ps.holder pl = false && !paying) = false) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (mab o)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false) :
    (activateMana mab paying c pl src k).pools = c.pools.set pl ((c.pools.getD pl {}).add a.out) ∧
    (activateMana mab paying c pl src k).snow =
      fun q => if q = pl then snowIn c pl + (if o.p.sup.testBit 1 then a.out.total else 0) else c.snow q := by
  unfold activateMana; simp only [hp, hf, hc, ha, ht, free, Bool.or_false, ne_eq, not_true_eq_false, ite_false, Bool.false_eq_true]; constructor <;> first | rfl | trivial

theorem getD_set_self (l : List Mana) (pl : Nat) (m : Mana) (h : pl < l.length) : (l.set pl m).getD pl {} = m := by
  simp [List.getD, h]

/-- 107.4h: mana from a snow source is snow mana: the pool's snow part grows by exactly what was made -/
theorem snow_source_adds (mab paying) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hp : (seatAllowed c.ps.s.g c.ps.holder pl = false && !paying) = false) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (mab o)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false) (hl : pl < c.pools.length)
    (hs : o.p.sup.testBit SB.Sup.snow = true) :
    snowIn (activateMana mab paying c pl src k) pl = snowIn c pl + a.out.total := by
  obtain ⟨h1, h2⟩ := activateMana_ok mab paying c pl src k o a hp hf hc ha ht free
  have hs' : o.p.sup.testBit 1 = true := hs
  have hle := snowIn_le c pl
  rw [show snowIn (activateMana mab paying c pl src k) pl = min ((activateMana mab paying c pl src k).snow pl) ((activateMana mab paying c pl src k).pools.getD pl {}).total from rfl]
  rw [h1, h2, getD_set_self _ _ _ hl, total_add]; simp only [ite_true, hs', Bool.false_eq_true, ite_false]
  omega

/-- 107.4h/205.4g: mana from a nonsnow source adds no snow mana -/
theorem nonsnow_source_same (mab paying) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (hp : (seatAllowed c.ps.s.g c.ps.holder pl = false && !paying) = false) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (mab o)[k]? = some a) (ht : (a.tapC && !tapOK o) = false) (free : detained c.ps.s.g src = false) (hl : pl < c.pools.length)
    (hs : o.p.sup.testBit SB.Sup.snow = false) :
    snowIn (activateMana mab paying c pl src k) pl = snowIn c pl := by
  obtain ⟨h1, h2⟩ := activateMana_ok mab paying c pl src k o a hp hf hc ha ht free
  have hs' : o.p.sup.testBit 1 = false := hs
  have hle := snowIn_le c pl
  rw [show snowIn (activateMana mab paying c pl src k) pl = min ((activateMana mab paying c pl src k).snow pl) ((activateMana mab paying c pl src k).pools.getD pl {}).total from rfl]
  rw [h1, h2, getD_set_self _ _ _ hl, total_add]; simp only [ite_true, hs', Bool.false_eq_true, ite_false]
  omega

/-- 107.4h: {S} is payable only with snow mana in the pool; mana never made by a snow source can't pay it -/
theorem snow_needs_snow (c : CS) (pl n : Nat) (hn : 0 < n) (h : snowIn c pl = 0) : snowPayable c pl n = false := by
  simp [snowPayable, h]; omega

/-- after the pool empties (500.4) no {S} can be paid until a snow source adds mana -/
theorem empty_no_snow (c : CS) (pl n : Nat) (hn : 0 < n) (h : (c.pools.getD pl {}).total = 0) :
    snowPayable c pl n = false := snow_needs_snow c pl n hn (snowIn_empty c pl h)

end CR.SnowPool

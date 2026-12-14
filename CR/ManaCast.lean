import CR.ManaAdd
import CR.GameValidP2
/-!
# 106.4 adding mana to the casting pool of the game (GAPS 306, ManaAdd wired)

`GameCast.CS.pools` is the per-seat mana pool the real cast (601.2h `GameCast.cast`, `Casting.pay`)
pays from. ManaAdd's pool (a function from the six types of 106.1b) and Casting's `Mana` record
are the same thing: `toMana` / `ofMana` are inverse. `addMana c pl first s` adds the mana of one
symbol to seat pl's casting pool (106.4, 106.8-106.11); every ManaAdd theorem carries over:

* addMana_total   the pool grows by exactly the symbol's amount (106.4)
* addMana_undefined   106.5: mana of an undefined type adds nothing; the whole cast state is unchanged
* addMana_mono / still_payable   adding mana never makes a payable cost unpayable (601.2h)
* addMana_other   other seats' pools are untouched (106.4: the player's own pool)
* addMana_game    adding mana changes no object, player, or stack (a mana ability's effect on the pool only)
-/
namespace CR.ManaCast
open CR CR.Gm CR.GameValid CR.ManaAdd

def toMana (p : Pool) : Mana := { w := p .W, u := p .U, b := p .B, r := p .R, g := p .G, c := p .C }

def ofMana (m : Mana) : Pool
  | .W => m.w | .U => m.u | .B => m.b | .R => m.r | .G => m.g | .C => m.c

theorem to_of (m : Mana) : toMana (ofMana m) = m := by cases m; rfl

theorem of_to (p : Pool) : ofMana (toMana p) = p := by funext x; cases x <;> rfl

theorem total_size (p : Pool) : (toMana p).total = size p := by
  simp [toMana, Mana.total, size]

/-- 106.4: the mana of one symbol goes into seat pl's casting pool -/
def addMana (c : CS) (pl : Nat) (first : Bool) (s : Sym) : CS :=
  { c with pools := c.pools.set pl (toMana (add (ofMana (c.pools.getD pl {})) first s)) }

theorem pool_after (c : CS) (pl : Nat) (first : Bool) (s : Sym) (h : pl < c.pools.length) :
    (addMana c pl first s).pools.getD pl {} = toMana (add (ofMana (c.pools.getD pl {})) first s) := by
  simp [addMana, List.getD_eq_getElem?_getD, List.getElem?_set_self h]

/-- 106.4: the pool grows by exactly the amount of the symbol -/
theorem addMana_total (c : CS) (pl : Nat) (first : Bool) (s : Sym) (h : pl < c.pools.length) :
    ((addMana c pl first s).pools.getD pl {}).total = (c.pools.getD pl {}).total + amount first s := by
  rw [pool_after c pl first s h, total_size, add_size, ← total_size, to_of]

/-- 106.5: an undefined type of mana: no mana is added, the cast state is the same -/
theorem addMana_undefined (c : CS) (pl : Nat) (first : Bool) (h : pl < c.pools.length) :
    addMana c pl first .undefined = c := by
  have : (c.pools.set pl (c.pools.getD pl {})) = c.pools := by
    apply List.ext_getElem?; intro i
    by_cases hi : i = pl
    · subst hi; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · simp [List.getElem?_set_ne (Ne.symm hi)]
  simp only [addMana, undefined_no_mana, to_of, this]

/-- the pool only grows, type by type -/
theorem addMana_mono (c : CS) (pl : Nat) (first : Bool) (s : Sym) (h : pl < c.pools.length) :
    let a := c.pools.getD pl {}; let b := (addMana c pl first s).pools.getD pl {}
    a.w ≤ b.w ∧ a.u ≤ b.u ∧ a.b ≤ b.b ∧ a.r ≤ b.r ∧ a.g ≤ b.g ∧ a.c ≤ b.c := by
  intro a b
  have hb : b = toMana (add (ofMana a) first s) := pool_after c pl first s h
  have m := fun x => add_mono (ofMana a) first s x
  rw [hb]
  exact ⟨m .W, m .U, m .B, m .R, m .G, m .C⟩

/-- 601.2h: a cost payable from the pool before is payable after adding mana -/
theorem still_payable (c : CS) (pl : Nat) (first : Bool) (s : Sym) (k : Cost)
    (h : pl < c.pools.length) (hp : (pay (c.pools.getD pl {}) k).isSome = true) :
    (pay ((addMana c pl first s).pools.getD pl {}) k).isSome = true := by
  have hm := addMana_mono c pl first s h
  have ht := addMana_total c pl first s h
  rw [pay_iff] at hp ⊢
  simp only at hm
  omega

/-- 106.4: only that player's pool changes -/
theorem addMana_other (c : CS) (pl q : Nat) (first : Bool) (s : Sym) (hq : q ≠ pl) :
    (addMana c pl first s).pools.getD q {} = c.pools.getD q {} := by
  simp [addMana, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hq)]

/-- adding mana touches nothing in the game but the pool -/
theorem addMana_game (c : CS) (pl : Nat) (first : Bool) (s : Sym) :
    (addMana c pl first s).ps = c.ps := rfl

/-- 106.13: moving all mana of seat a's pool into seat b's keeps the total -/
def drainTo (c : CS) (a b : Nat) : CS :=
  if a = b ∨ c.pools.length ≤ a ∨ c.pools.length ≤ b then c
  else
    let amounts := drain (ofMana (c.pools.getD a {})) (ofMana (c.pools.getD b {}))
    { c with
      pools := (c.pools.set a (toMana amounts.1)).set b (toMana amounts.2)
      snow := fun q => if q = a then 0 else if q = b then snowIn c a + snowIn c b else c.snow q }

theorem drainTo_self (c : CS) (a : Nat) : drainTo c a a = c := by
  simp [drainTo]

theorem drainTo_total (c : CS) (a b : Nat) (hab : a ≠ b) (ha : a < c.pools.length) (hb : b < c.pools.length) :
    ((drainTo c a b).pools.getD a {}).total + ((drainTo c a b).pools.getD b {}).total =
      (c.pools.getD a {}).total + (c.pools.getD b {}).total := by
  have e1 : (drainTo c a b).pools.getD a {} =
      toMana (drain (ofMana (c.pools.getD a {})) (ofMana (c.pools.getD b {}))).1 := by
    simp [drainTo, List.getD_eq_getElem?_getD, hab, Ne.symm hab, ha, Nat.not_le.mpr ha, Nat.not_le.mpr hb]
  have e2 : (drainTo c a b).pools.getD b {} =
      toMana (drain (ofMana (c.pools.getD a {})) (ofMana (c.pools.getD b {}))).2 := by
    simp [drainTo, List.getD_eq_getElem?_getD, hab, hb, Nat.not_le.mpr ha, Nat.not_le.mpr hb]
  rw [e1, e2, total_size, total_size, drain_total, ← total_size, ← total_size, to_of, to_of]

/-- A resolving spell or ability emits a request to add mana. Its
priority window applies the request to the casting pool exactly once. -/
def manaGainTag : Nat := 96

def manaGainEvent (seat : Nat) (mana : Mana) : Event :=
  .ext manaGainTag [(seat : Int), (mana.w : Int), (mana.u : Int), (mana.b : Int),
    (mana.r : Int), (mana.g : Int), (mana.c : Int)]

def manaGainE (seat : Nat) (mana : Mana) : EffI :=
  .book (fun g => { g with evs := g.evs ++ [manaGainEvent seat mana] }) (by intro g; simp)

def applyManaGain (pools : List Mana) : Event → List Mana
  | .ext tag [seat, w, u, b, r, g, c] =>
    if tag = manaGainTag && 0 ≤ seat then
      let mana : Mana := ⟨w.toNat, u.toNat, b.toNat, r.toNat, g.toNat, c.toNat⟩
      pools.set seat.toNat ((pools.getD seat.toNat {}).add mana)
    else pools
  | _ => pools

def manaDrainTag : Nat := 97

def manaDrainEvent (source destination : Nat) : Event :=
  .ext manaDrainTag [(source : Int), (destination : Int)]

def manaDrainE (source destination : Nat) : EffI :=
  .book (fun g => { g with evs := g.evs ++ [manaDrainEvent source destination] }) (by intro g; simp)

/-! ## 701.10f: double one type in a player's pool -/

def manaDoubleTag : Nat := 120

private def manaTypeCode : ManaAdd.MT → Nat
  | .W => 0 | .U => 1 | .B => 2 | .R => 3 | .G => 4 | .C => 5

private def manaTypeAt (code : Int) : Option ManaAdd.MT :=
  if code < 0 then none else [ManaAdd.MT.W, .U, .B, .R, .G, .C][code.toNat]?

def manaDoubleEvent (player : Nat) (kind : ManaAdd.MT) : Event :=
  .ext manaDoubleTag [(player : Int), Int.ofNat (manaTypeCode kind)]

def manaDoubleE (player : Nat) (kind : ManaAdd.MT) : EffI :=
  .book (fun g => { g with evs := g.evs ++ [manaDoubleEvent player kind] }) (by intro g; simp)

/-- Add the current amount of the specified type. The new mana comes from
this effect, so it does not copy how the original mana was produced. -/
def doubleMana (c : CS) (player : Nat) (kind : ManaAdd.MT) : CS :=
  let p := ofMana (c.pools.getD player {})
  { c with pools := c.pools.set player (toMana (addT p kind (p kind))) }

theorem doubleMana_pool (c : CS) (player : Nat) (kind test : ManaAdd.MT)
    (valid : player < c.pools.length) :
    ofMana ((doubleMana c player kind).pools.getD player {}) test =
      if test = kind then 2 * ofMana (c.pools.getD player {}) test
      else ofMana (c.pools.getD player {}) test := by
  simp only [doubleMana, List.getD_eq_getElem?_getD, List.getElem?_set_self valid,
    Option.getD_some, of_to, addT]
  by_cases equal : test = kind <;> simp [equal] <;> omega

def applyManaEvent (c : CS) : Event → CS
  | .ext tag [source, destination] =>
    if tag = manaDrainTag && 0 ≤ source && 0 ≤ destination then
      drainTo c source.toNat destination.toNat
    else if tag = manaDoubleTag && 0 ≤ source then
      ((manaTypeAt destination).map (doubleMana c source.toNat)).getD c
    else c
  | event => { c with pools := applyManaGain c.pools event }

def syncManaEffects (before : CS) (after : PS) : CS :=
  let events := after.s.g.evs.drop before.ps.s.g.evs.length
  let updated := events.foldl applyManaEvent before
  { before with ps := after, pools := updated.pools, snow := updated.snow }

@[simp] theorem syncManaEffects_ps (before : CS) (after : PS) :
    (syncManaEffects before after).ps = after := rfl

theorem applyManaGain_event (pools : List Mana) (seat : Nat) (mana : Mana) :
    applyManaGain pools (manaGainEvent seat mana) = pools.set seat ((pools.getD seat {}).add mana) := by
  cases mana
  simp [applyManaGain, manaGainEvent]

theorem syncManaEffects_gain (before : CS) (after : PS) (seat : Nat) (mana : Mana)
    (h : after.s.g.evs = before.ps.s.g.evs ++ [manaGainEvent seat mana]) :
    (syncManaEffects before after).pools =
      before.pools.set seat ((before.pools.getD seat {}).add mana) := by
  simp [syncManaEffects, h, applyManaEvent, manaGainEvent, applyManaGain, Mana.add]

theorem syncManaEffects_drain (before : CS) (after : PS) (source destination : Nat)
    (h : after.s.g.evs = before.ps.s.g.evs ++ [manaDrainEvent source destination]) :
    (syncManaEffects before after).pools = (drainTo before source destination).pools ∧
      (syncManaEffects before after).snow = (drainTo before source destination).snow := by
  simp [syncManaEffects, h, applyManaEvent, manaDrainEvent]

theorem syncManaEffects_double (before : CS) (after : PS) (player : Nat) (kind : ManaAdd.MT)
    (h : after.s.g.evs = before.ps.s.g.evs ++ [manaDoubleEvent player kind]) :
    (syncManaEffects before after).pools = (doubleMana before player kind).pools := by
  cases kind <;> simp [syncManaEffects, h, applyManaEvent, manaDoubleEvent, manaDrainTag,
    manaDoubleTag, manaTypeCode, manaTypeAt]

end CR.ManaCast

import CR.GameFlashback
import CR.Commander
/-!
# One general cast: 601.2 from ANY zone, with a permission rule (601.3) that names the cost

601.3: a player can begin to cast a spell only if a rule or effect allows casting it from
its zone. `perm z name` = none (not allowed from zone z) or the cost to pay (mana cost, an
alternative cost like flashback 702.34 / escape 702.138, or + commander tax 903.8).
Hand casting = perm .hand = some (mana cost). Every cast-from-zone keyword is DATA for this.
-/
namespace CR.Gm
open CR
open CR.Cmd (findIn toStackFrom)


def castFrom (perm : Zone → Nat → Option Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (z : Zone) (pl i : Nat) : CS :=
  if seatAllowed c.ps.s.g c.ps.holder pl = false then c else
  match findIn c.ps.s.g z pl i with
  | none => c
  | some o =>
    match perm z o.p.name with
    | none => c
    | some k =>
      if !mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty then c else
      match payS c pl k with
      | none => c
      | some p' =>
        let s0 := c.ps.s
        let s1 : WG := { s0 with g := recordCastColors s0.g (castPaymentColors s0.g (c.pools.getD pl {}) p') (toStackFrom s0.g o), stack := (s0.g.fresh, 0) :: s0.stack }
        { ps := { c.ps with s := s1, passes := 0 }, pools := c.pools.set pl p', snow := snowAfter c pl k.snowS }

/-! ## Theorems (all zones, all permission rules) -/

/-- 601.3: no rule allows it from that zone -> nothing happens -/
theorem castFrom_forbidden (perm sorc m) (c : CS) (z : Zone) (pl i : Nat) (o : GO)
    (hf : findIn c.ps.s.g z pl i = some o) (hp : perm z o.p.name = none) : castFrom perm sorc m c z pl i = c := by
  unfold castFrom; split
  · rfl
  · rw [hf]; simp only [hp]

theorem castFrom_priority (perm sorc m) (c : CS) (z : Zone) (pl i : Nat) (h : seatAllowed c.ps.s.g c.ps.holder pl = false) :
    castFrom perm sorc m c z pl i = c := by unfold castFrom; rw [if_pos h]

theorem castFrom_unpaid (perm sorc m) (c : CS) (z : Zone) (pl i : Nat) (o : GO) (k : Cost)
    (hf : findIn c.ps.s.g z pl i = some o) (hp : perm z o.p.name = some k)
    (hn : payS c pl k = none) : castFrom perm sorc m c z pl i = c := by
  unfold castFrom; split
  · rfl
  · rw [hf]; simp only [hp]; split
    · rfl
    · rw [hn]

/-- every cast either changes nothing or adds exactly one stack object, from the named zone -/
theorem castFrom_one (perm sorc m) (c : CS) (z : Zone) (pl i : Nat) :
    castFrom perm sorc m c z pl i = c ∨
    (castFrom perm sorc m c z pl i).ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack := by
  unfold castFrom; split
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

/-- the zone event names where the card came from (603.6 "cast from graveyard" triggers can read it) -/
theorem toStackFrom_event (g : Game) (o : GO) :
    (toStackFrom g o).evs = g.evs ++ [.zone o.p.id g.fresh o.zone .stack] := rfl

/-- flashback's graveyard move is exactly the general one -/
theorem gyToStack_general (g : Game) (o : GO) (h : o.zone = .graveyard) : gyToStack g o = toStackFrom g o := by
  simp [gyToStack, toStackFrom, h]

theorem findHand_general (g : Game) (pl i : Nat) : findHand g pl i = findIn g .hand pl i := rfl

theorem findIn_zone (g : Game) (z : Zone) (pl i : Nat) (o : GO) (h : findIn g z pl i = some o) : o.zone = z := by
  have := List.find?_some h; simp at this; exact this.1.2

/-- 601.3 for the hand: ordinary casting (GameCast.cast) with no effect-granted permission
waiting IS the general rule with "from hand, pay the mana cost" as the permission. -/
theorem cast_general (cost : Nat → Cost) (sorc m) (c : CS) (pl i : Nat) (hf0 : c.ps.s.g.fcast = []) (hl0 : c.ps.s.g.lcast = []) (he0 : c.ps.s.g.ext 10 = []) (ha : adventureFor c.ps.s.g pl i = false)
    (hp : preparedFor c.ps.s.g pl i = false) :
    cast cost sorc m c pl i = castFrom (fun z n => if z = .hand then some (cost n) else none) sorc m c .hand pl i := by
  have hfr : freeFor c.ps.s.g pl i = false := by simp [freeFor, hf0]
  unfold cast castFrom; rw [findCast_hand _ _ _ hf0 hl0 he0 ha hp, findHand_general, hfr]
  simp only [and_true]
  split
  · rfl
  · cases hf : findIn c.ps.s.g .hand pl i with
    | none => rfl
    | some o =>
      have hz := findIn_zone _ _ _ _ _ hf
      simp only [if_true, true_and]
      split
      · rename_i hm; rw [if_pos (by simp [hm])]
      · rename_i hm
        have hm' : mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true := by
          cases h : mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty
          · exact absurd h hm
          · rfl
        rw [if_neg (by simp [hm'])]
        have holder : holderOf o = pl := by
          have found := List.find?_some hf
          simp [findIn] at found
          exact found.2
        have : toStack c.ps.s.g o (some pl) = toStackFrom c.ps.s.g o := by
          simp [toStack, toStackFrom, stackMove, stackCard, StickerClock.renewSelected, hz, hf0, holder]
        rw [spellPay_hand _ _ _ _ _ hz]
        cases hp : payS c pl (cost o.p.name) <;> simp [this]

theorem findGy_general (g : Game) (pl i : Nat) : findGy g pl i = findIn g .graveyard pl i := rfl

/-- 702.34a: flashback casting IS the general rule with "from graveyard, pay the flashback cost". -/
theorem castFb_general (fbCost : Nat → Option Cost) (sorc m) (x : FS') (pl i : Nat) :
    (castFb fbCost sorc m x pl i).c =
      castFrom (fun z n => if z = .graveyard then fbCost n else none) sorc m x.c .graveyard pl i := by
  unfold castFb castFrom; rw [findGy_general]
  split
  · rfl
  · cases hf : findIn x.c.ps.s.g .graveyard pl i with
    | none => rfl
    | some o =>
      have hz := findIn_zone _ _ _ _ _ hf
      simp only [if_true]
      cases fbCost o.p.name with
      | none => rfl
      | some k =>
        simp only
        split
        · rfl
        · cases hp : payS x.c pl k <;> simp [gyToStack_general _ _ hz]

/-- 903.8: commander casting IS the general rule with "from command zone, pay cost + tax". -/
theorem castCmd_general (cost : Nat → Cost) (sorc m) (x : CR.Cmd.CC) (pl i : Nat) :
    (CR.Cmd.castCmd cost sorc m x pl i).c =
      castFrom (fun z n => if z = .command then some (CR.Cmd.cmdCost (cost n) (x.casts n) 0 0) else none)
        sorc m x.c .command pl i := by
  unfold CR.Cmd.castCmd castFrom
  have : CR.Cmd.findCmd x.c.ps.s.g pl i = findIn x.c.ps.s.g .command pl i := rfl
  rw [this]
  split
  · rfl
  · cases hf : findIn x.c.ps.s.g .command pl i with
    | none => rfl
    | some o =>
      simp only [if_true]
      split
      · rfl
      · cases hp : payS x.c pl (Cmd.cmdCost (cost o.p.name) (x.casts o.p.name) 0 0) <;> rfl

end CR.Gm

import CR.KwR100b
/-!
# W2 K03: casting timing from the card types (Rules.tyTime), flash by cost choice (Rules.flashIf)

W2 hub pass (GameValidAllP4.castC): the timing rule the cast input hands to the cast (`Gm.cast`, the
601.3/307.1 check `mayCast`) for the object o being cast is
`sorcL g pl i o.p.name (sorcW (ckR R o) o alt adds R.sorc)`: under a lasting permission restricted to
sorcery timing that; else as though it had flash when the cost choices give it (601.3c, 702.48a);
else, with `R.tyTime`, from o's card types: sorcery timing unless o is an instant (a kindred instant
included) or has flash (`tySorc`). Every theorem is quantified over all rules records with tyTime, all
loop states and objects.
-/
namespace CR.CovW2_K03
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- the timing rule the cast input passes to the cast for object o (read off castC) -/
def castSorc (R : Rules) (g : Game) (pl i : Nat) (o : GO) (alt : Option Nat) (adds : List Nat) : Nat → Bool :=
  sorcL g pl i o.p.name (sorcW (ckR R o) o alt adds (ckR R o).sorc)

/-- the timing rule for o itself: from its types, unless a lasting sorcery-timed permission is used or the
cost choices give it flash -/
theorem castSorc_self (R : Rules) (g : Game) (pl i : Nat) (o : GO) (alt : Option Nat) (adds : List Nat)
    (hT : R.tyTime = true) (hl : lastFor g pl i = false) :
    castSorc R g pl i o alt adds o.p.name = (!R.flashIf o.p.name alt adds && tySorc R o) := by
  simp [castSorc, sorcL, sorcW, hl, hT, ckR, tySorc]

/-- SCHEMA (307.1/601.3): a cast whose timing rule requires sorcery timing outside its controller's main
phase with an empty stack does nothing (Gm.cast returns its state), unless an effect lets it be cast now -/
theorem timed_refused (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) (o : GO)
    (hf : findCast c.ps.s.g pl i = some o) (hs : sorc o.p.name = true) (hfree : freeFor c.ps.s.g pl i = false)
    (hm : CR.mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    Gm.cast cost sorc m c pl i = c := by
  unfold Gm.cast
  split
  · rfl
  · rw [hf]; simp only [hs] at *; simp [hfree, hm]

/-- SCHEMA (304.1/702.8a): with no sorcery timing the cast is decided without any timing condition: it
is the cast made as though in the caster's main phase with nothing else timed -/
theorem untimed_cast (cost : Nat → Cost) (sorc : Nat → Bool) (m : Bool) (c : CS) (pl i : Nat) (o : GO)
    (hf : findCast c.ps.s.g pl i = some o) (hs : sorc o.p.name = false) :
    Gm.cast cost sorc m c pl i = Gm.cast cost (fun _ => false) true c pl i := by
  unfold Gm.cast
  split
  · rfl
  · rw [hf]; simp [hs, CR.mayCast]

/-- the card types of the theorems below (205.2a, Perm.ctype bits) -/
def hasT (o : GO) (t : Nat) : Bool := o.p.ctype.testBit t

/-- SCHEMA: a card whose types do not include instant and that has no flash is cast at sorcery timing by
the cast input: outside its controller's main phase with an empty stack the cast does nothing -/
theorem noninstant_sorcery (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor c.ps.s.g pl i = false) (hfl : R.flashO o = false)
    (hfi : R.flashIf o.p.name alt adds = false) (hi : hasT o SB.CT.instant = false)
    (hf : findCast c.ps.s.g pl i = some o) (hfree : freeFor c.ps.s.g pl i = false)
    (hm : CR.mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    Gm.cast cost (castSorc R c.ps.s.g pl i o alt adds) m c pl i = c := by
  apply timed_refused cost _ m c pl i o hf _ hfree hm
  rw [castSorc_self R _ pl i o alt adds hT hl]; simp [tySorc, hfl, hfi, show o.p.ctype.testBit SB.CT.instant = false from hi]

/-- THEOREM (301.1): an artifact card (not an instant, no flash) is cast only in its controller's main
phase with an empty stack -/
theorem artifact_timing (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor c.ps.s.g pl i = false) (hfl : R.flashO o = false)
    (hfi : R.flashIf o.p.name alt adds = false) (_ha : hasT o SB.CT.artifact = true) (hi : hasT o SB.CT.instant = false)
    (hf : findCast c.ps.s.g pl i = some o) (hfree : freeFor c.ps.s.g pl i = false)
    (hm : CR.mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    Gm.cast cost (castSorc R c.ps.s.g pl i o alt adds) m c pl i = c :=
  noninstant_sorcery R c cost m pl i o alt adds hT hl hfl hfi hi hf hfree hm

/-- THEOREM (302.1): a creature card, the same -/
theorem creature_timing (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor c.ps.s.g pl i = false) (hfl : R.flashO o = false)
    (hfi : R.flashIf o.p.name alt adds = false) (_hc : o.p.isCreature = true) (hi : hasT o SB.CT.instant = false)
    (hf : findCast c.ps.s.g pl i = some o) (hfree : freeFor c.ps.s.g pl i = false)
    (hm : CR.mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    Gm.cast cost (castSorc R c.ps.s.g pl i o alt adds) m c pl i = c :=
  noninstant_sorcery R c cost m pl i o alt adds hT hl hfl hfi hi hf hfree hm

/-- THEOREM (303.1): an enchantment card, the same -/
theorem enchantment_timing (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor c.ps.s.g pl i = false) (hfl : R.flashO o = false)
    (hfi : R.flashIf o.p.name alt adds = false) (_he : hasT o SB.CT.enchantment = true) (hi : hasT o SB.CT.instant = false)
    (hf : findCast c.ps.s.g pl i = some o) (hfree : freeFor c.ps.s.g pl i = false)
    (hm : CR.mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    Gm.cast cost (castSorc R c.ps.s.g pl i o alt adds) m c pl i = c :=
  noninstant_sorcery R c cost m pl i o alt adds hT hl hfl hfi hi hf hfree hm

/-- THEOREM (306.1): a planeswalker card, the same -/
theorem planeswalker_timing (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor c.ps.s.g pl i = false) (hfl : R.flashO o = false)
    (hfi : R.flashIf o.p.name alt adds = false) (_hp : o.p.pw = true) (hi : hasT o SB.CT.instant = false)
    (hf : findCast c.ps.s.g pl i = some o) (hfree : freeFor c.ps.s.g pl i = false)
    (hm : CR.mayCast true m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false) :
    Gm.cast cost (castSorc R c.ps.s.g pl i o alt adds) m c pl i = c :=
  noninstant_sorcery R c cost m pl i o alt adds hT hl hfl hfi hi hf hfree hm

/-- THEOREM (304.1): an instant card is cast with no timing condition: any time its caster could cast at
all (priority; the cast checks it) -/
theorem instant_timing (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor c.ps.s.g pl i = false) (hi : hasT o SB.CT.instant = true)
    (hf : findCast c.ps.s.g pl i = some o) :
    Gm.cast cost (castSorc R c.ps.s.g pl i o alt adds) m c pl i = Gm.cast cost (fun _ => false) true c pl i := by
  apply untimed_cast cost _ m c pl i o hf
  rw [castSorc_self R _ pl i o alt adds hT hl]; simp [tySorc, show o.p.ctype.testBit SB.CT.instant = true from hi]

/-- THEOREM (300.2): an object with several card types combines them: it is timed as a sorcery exactly
when none of its types is instant (an artifact creature, an enchantment creature, ... follows sorcery
timing; an instant with another type does not) -/
theorem several_types (R : Rules) (g : Game) (pl i : Nat) (o : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor g pl i = false) (hfl : R.flashO o = false) (hfi : R.flashIf o.p.name alt adds = false) :
    castSorc R g pl i o alt adds o.p.name = !hasT o SB.CT.instant := by
  rw [castSorc_self R g pl i o alt adds hT hl]; simp [tySorc, hfl, hfi, hasT]

/-- THEOREM (300.2b, 308.1): a kindred card casts as its other card type: a kindred instant is timed as an
instant, any other kindred card (no instant type) as a sorcery; the kindred type itself plays no part -/
theorem kindred_other_type (R : Rules) (g : Game) (pl i : Nat) (o o' : GO) alt adds
    (hT : R.tyTime = true) (hl : lastFor g pl i = false) (hfl : R.flashO o = R.flashO o') (hn : o'.p.name = o.p.name)
    (hk : o'.p.ctype = o.p.ctype ||| 2 ^ SB.CT.kindred) (hni : SB.CT.kindred ≠ SB.CT.instant) :
    castSorc R g pl i o' alt adds o'.p.name = castSorc R g pl i o alt adds o.p.name := by
  rw [castSorc_self R g pl i o' alt adds hT hl, castSorc_self R g pl i o alt adds hT hl, hn]
  simp only [tySorc, hfl, hk, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_true_eq]
  simp [show ¬ SB.CT.kindred = SB.CT.instant from hni]

/-- THEOREM (601.3c, 601.3d): a spell that may be cast as though it had flash only if an alternative or
additional cost is paid (or a condition met, given as that choice) begins to be cast as though it had
flash: with that choice the timing rule imposes nothing -/
theorem flash_if_paid (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds
    (hl : lastFor c.ps.s.g pl i = false) (hfi : R.flashIf o.p.name alt adds = true)
    (hf : findCast c.ps.s.g pl i = some o) :
    Gm.cast cost (castSorc R c.ps.s.g pl i o alt adds) m c pl i = Gm.cast cost (fun _ => false) true c pl i := by
  apply untimed_cast cost _ m c pl i o hf
  simp [castSorc, sorcL, sorcW, hl, hfi, ckR]

/-- A conditional flash permission changes the timing check only when
it applies to this caster and proposal. -/
theorem conditional_flash_timing (R : Rules) (g : Game) (player : Nat) (card : GO)
    (faceDown : Bool) (alt : Option Nat) (adds : List Nat)
    (allowed : R.flashWhen g player card faceDown alt adds = true) :
    sorcProposal R g player card faceDown alt adds card.p.name = false := by
  simp [sorcProposal, allowed]

theorem conditional_flash_inactive (R : Rules) (g : Game) (player : Nat) (card : GO)
    (faceDown : Bool) (alt : Option Nat) (adds : List Nat)
    (denied : R.flashWhen g player card faceDown alt adds = false) :
    sorcProposal R g player card faceDown alt adds = sorcW R card alt adds R.sorc := by
  funext name
  simp [sorcProposal, denied]

end CR.CovW2_K03

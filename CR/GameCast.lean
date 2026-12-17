import CR.Casting
import CR.GamePass
import CR.StickerClock
import CR.PrepareOne
/-!
# Casting a spell on the combined game (601.2, 117.1a, 117.3c, 307.1, 734)

* 117.1a/601.2 only the player with priority casts; 307.1 sorcery timing (Casting.mayCast)
* 601.2a the card moves from hand to the stack — a NEW object (400.7) with a zone event
* 601.2f-h total cost paid from the caster's pool (Casting.pay; conserves mana)
* 117.3c the caster keeps priority;   727 an illegal/unpayable cast leaves the game unchanged
Card data: `cost : Nat → Cost` and `sorc : Nat → Bool` by card (name) id.
-/
namespace CR.Gm
open CR

structure CS where
  ps    : PS
  pools : List Mana              -- per seat
  snow  : Nat → Nat := fun _ => 0   -- 107.4h (R23, GAPS 314): per seat, how much of the pool came from snow sources (read through snowIn)
  fireK : Nat → Nat := fun _ => 0   -- 702.189a (R42, GAPS 338 (2)): per seat, red mana in the pool not lost until end of combat (CR/KwFirebendLoop.emptyF)

/-- 107.4h/106.11 (R23): the snow mana in pl's pool. Payments spend non-snow mana first (OWN CALL,
HOLES R23-1: 601.2h lets the player pick; keeping snow is never worse), so the snow part is the
recorded amount capped by what is left; an emptied pool (500.4) has none. -/
def snowIn (c : CS) (pl : Nat) : Nat := min (c.snow pl) (c.pools.getD pl {}).total

/-- 107.4f/107.4h: a mana payment with no life choice charges each unresolved
Phyrexian symbol as colored mana. Its {S} portion needs enough snow mana (snowIn). -/
def payS (c : CS) (pl : Nat) (k : Cost) : Option Mana :=
  if k.snowS ≤ snowIn c pl then pay (c.pools.getD pl {}) k.allMana else none

theorem payS_pay {c : CS} {pl : Nat} {k : Cost} {p : Mana} (h : payS c pl k = some p) : pay (c.pools.getD pl {}) k.allMana = some p := by
  unfold payS at h; split at h
  · exact h
  · cases h

/-- no {S} part: exactly the old payment -/
theorem payS_nosnow (c : CS) (pl : Nat) (k : Cost) (h : k.snowS = 0) : payS c pl k = pay (c.pools.getD pl {}) k.allMana := by
  simp [payS, h]

/-- 107.4h (R24): the {S} part was paid with snow mana: the snow record drops by it (the rest of the
cost is paid with non-snow mana first, the R23-1 default; snowIn caps the record by the pool) -/
def snowAfter (c : CS) (pl s : Nat) : Nat → Nat := fun q => if q = pl then c.snow q - s else c.snow q

def findHand (g : Game) (pl i : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == i && o.zone == .hand && holderOf o == pl

/-- 608.2g/601.3: an effect lets pl cast object i now (Game.fcast) -/
def freeFor (g : Game) (pl i : Nat) : Bool := g.fcast.any (fun f => f.1 == pl && f.2.1 == i)

/-- the object an fcast permission names, if it is in a zone a spell can be cast from (not the
stack, not the battlefield) -/
def findFree (g : Game) (pl i : Nat) : Option GO :=
  if freeFor g pl i && !(g.objs.any fun o => o.p.id == i && o.p.nontrad) then g.objs.find? (fun o => o.p.id == i && o.zone != .stack && (o.zone != .battlefield && o.zone != .phased)) else none   -- 702.26b (R32): never a phased-out permanent   -- 313.2/314.2/315.3/901.x (R86): never a nontraditional card

/-- 701.65a/601.3 (R31, GAPS 324): an exiled object pl may cast under a lasting permission (Game.lcast) -/
def lastFor (g : Game) (pl i : Nat) : Bool := g.lcast.any (fun f => f.1 == pl && f.2.1 == i)

/-- 702.170d/702.143a/d (R31): restrictions of a lasting permission on object i: (id, turn tag =
Game.cleanups when given, castable only on a later turn?, only at sorcery timing?) -/
def lastRestr (g : Game) (i : Nat) : Option (Nat × Nat × Bool × Bool) := g.lcastT.find? (·.1 == i)

/-- the permission may be used now: no restriction, or (if "on a later turn") a cleanup has happened
since it was given (514.2 ends the turn it was given in) -/
def laterOK (g : Game) (i : Nat) : Bool :=
  match lastRestr g i with
  | some r => !r.2.2.1 || decide (r.2.1 < g.cleanups)
  | none => true

/-- 702.170d: the permission is "during their main phase while the stack is empty" (sorcery timing) -/
def lastSorc (g : Game) (i : Nat) : Bool := ((lastRestr g i).map (·.2.2.2)).getD false

/-- A resolving Adventure names the controller and the new exiled card
identity. This permission carries no alternate mana cost. -/
def adventurePlayTag : Nat := 214

def adventureFor (g : Game) (player card : Nat) : Bool :=
  (g.ext adventurePlayTag).contains [(player : Int), (card : Int)]

def adventureFront (o : GO) : Bool :=
  o.lay == Lay.adventure && o.nrm.isSome && !o.altUp && !o.copy && !o.token

/-- The current controller of the linked permanent may cast its prepared copy. -/
def preparedFor (g : Game) (player card : Nat) : Bool :=
  ((objById g card).bind (PrepareOne.controllerOf g)) == some player

def findLast (g : Game) (pl i : Nat) : Option GO :=
  let alternate := lastFor g pl i && laterOK g i
  let prepared := preparedFor g pl i
  if alternate || adventureFor g pl i || prepared then
    g.objs.find? fun o => o.p.id == i && o.zone == .exile &&
      (alternate || (adventureFor g pl i && adventureFront o) ||
        (prepared && PrepareOne.controllerOf g o == some pl))
  else none

/-- 601.3 (R35, GAPS 344): a card's own static ability lets its owner cast it from their graveyard
(flashback 702.34a, escape 702.138a, harmonize 702.180a, ...). The loop's cast input that uses such a
permission (card data Rules.gyc, GameValidAllP4.gyP) writes the row [pl, card id] into Game.ext 10
for that cast; the row names a card id, so it ends with the card's move to the stack (400.7) -/
def gycFor (g : Game) (pl i : Nat) : Bool := (g.ext 10).any (· == [Int.ofNat pl, Int.ofNat i])

def findGyc (g : Game) (pl i : Nat) : Option GO :=
  if gycFor g pl i then g.objs.find? (fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl) else none

theorem findGyc_spec (g : Game) (pl i : Nat) (o : GO) (h : findGyc g pl i = some o) :
    o ∈ g.objs ∧ o.p.id = i ∧ o.zone = .graveyard ∧ o.owner = pl := by
  unfold findGyc at h; split at h
  · have := List.mem_of_find?_eq_some h; have hp := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨this, hp.1.1, hp.1.2, hp.2⟩
  · cases h

/-- 601.3: what pl may begin to cast: a card in their hand, an object an effect lets them cast now,
or an exiled object under a lasting permission, or (R35) a graveyard card under its own permission -/
def findCast (g : Game) (pl i : Nat) : Option GO :=
  match findHand g pl i with
  | some o => some o
  | none => match findFree g pl i with
    | some o => some o
    | none => match findLast g pl i with
      | some o => some o
      | none => findGyc g pl i

/-- 601.2a: the card enters the stack as a new object with the entry timestamp. -/
def stackCard (g : Game) (o : GO) (caster : Option Nat := none) : GO :=
  { o with zone := .stack, p := ({ o.p with id := g.fresh, ts := g.fresh, ctrl := caster.getD (holderOf o) }).reborn }

def stackMove (g : Game) (o : GO) (source : Zone) (caster : Option Nat := none) : Game :=
  let moved : Game := { g with
    objs := g.objs.filter (fun x => x.p.id != o.p.id) ++ [stackCard g o caster]
    fresh := g.fresh + 1
    evs := g.evs ++ [.zone o.p.id g.fresh source .stack] }
  StickerClock.renewSelected (fun x => x.p.id == o.p.id && x.zone == source) .stack g moved

/-- The cast consumes any free-cast permission for the old card identity. -/
def toStack (g : Game) (o : GO) (caster : Option Nat := none) : Game :=
  { stackMove g o o.zone caster with fcast := g.fcast.filter (fun f => f.2.1 != o.p.id) }

@[simp] theorem stackMove_objs (g : Game) (o : GO) (source : Zone) (caster : Option Nat := none) :
    (stackMove g o source caster).objs = g.objs.filter (fun x => x.p.id != o.p.id) ++ [stackCard g o caster] := rfl

@[simp] theorem stackMove_events (g : Game) (o : GO) (source : Zone) (caster : Option Nat := none) :
    (stackMove g o source caster).evs = g.evs ++ [.zone o.p.id g.fresh source .stack] := rfl

theorem stackCard_timestamp (g : Game) (o : GO) (caster : Option Nat := none) :
    (stackCard g o caster).p.ts = g.fresh := rfl

theorem stackCard_caster (g : Game) (o : GO) (player : Nat) :
    (stackCard g o (some player)).owner = o.owner ∧
      (stackCard g o (some player)).p.ctrl = player := ⟨rfl, rfl⟩

def anyTypeCastTag : Nat := 140

/-- Lasting permission entries are added at the front of their list. A
row's position from the end distinguishes a later permission for the same card. -/
def anyTypeCastRow (g : Game) (player card : Nat) (lasting : Bool) : Option (List Int) :=
  if lasting then
    (g.lcast.findIdx? (fun row => row.1 == player && row.2.1 == card)).map fun index =>
      [(player : Int), (card : Int), 1, Int.ofNat (g.lcast.length - index)]
  else if freeFor g player card then some [(player : Int), (card : Int), 0] else none

/-- Ordinary hand casts retain their payment rule. A free-cast permission,
when available, takes precedence over a lasting permission for that card. -/
def anyTypeCast (g : Game) (player card : Nat) (source : GO) : Bool :=
  let free := freeFor g player card
  source.zone != .hand && (free || source.zone == .exile) &&
    (anyTypeCastRow g player card (!free)).any ((g.ext anyTypeCastTag).contains)

/-- 118.14: convert only the mana payment, after all spell choices and
reductions. A snow requirement still needs mana from a snow source. -/
def anyTypeCost (k : Cost) : Cost :=
  { k with colored := {}, phy := {}, generic := k.generic + k.colored.total + k.phy.total }

def spellPay (c : CS) (player card : Nat) (source : GO) (k : Cost) : Option Mana :=
  payS c player (if anyTypeCast c.ps.s.g player card source then anyTypeCost k else k)

theorem spellPay_hand (c : CS) (player card : Nat) (o : GO) (k : Cost) (hand : o.zone = .hand) :
    spellPay c player card o k = payS c player k := by
  simp [spellPay, anyTypeCast, hand]

theorem spellPay_findHand (c : CS) (player card : Nat) (o : GO) (k : Cost)
    (found : findHand c.ps.s.g player card = some o) :
    spellPay c player card o k = payS c player k := by
  have fields := List.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at fields
  exact spellPay_hand c player card o k fields.1.2

theorem spellPay_conserves (c : CS) (player card : Nat) (o : GO) (k : Cost) (pool : Mana)
    (paid : spellPay c player card o k = some pool) :
    pool.total + k.allMana.colored.total + (k.allMana.generic + k.allMana.snowS) =
      (c.pools.getD player {}).total := by
  unfold spellPay at paid
  split at paid
  · have kept := pay_conserves _ _ _ (payS_pay paid)
    rw [Cost.allMana_plain _ (by rfl : (anyTypeCost k).phy = {})] at kept
    rw [Cost.allMana_colored_total]
    have generic : k.allMana.generic = k.generic := by
      unfold Cost.allMana; split <;> rfl
    change pool.total + 0 + (k.generic + k.colored.total + k.phy.total + k.snowS) = _ at kept
    rw [generic, Cost.allMana_snow]
    omega
  · exact pay_conserves _ _ _ (payS_pay paid)

/-- The colors removed from the pool by a successful mana payment.
Colorless mana never contributes. -/
def manaColorsPaid (before after : Mana) : List Int :=
  [(0, before.w, after.w), (1, before.u, after.u), (2, before.b, after.b),
    (3, before.r, after.r), (4, before.g, after.g)].filterMap fun (color, old, remaining) =>
      if remaining < old then some color else none

def assistColorsTag : Nat := 149

def assistColors (g : Game) (spell : Nat) : List Int :=
  (((g.ext assistColorsTag).find? (fun row => row.head? == some (Int.ofNat spell))).map
    (·.drop 1)).getD []

/-- 702.44b and 702.132a: each color paid by either participant is counted once. -/
def castPaymentColors (g : Game) (before after : Mana) : Nat :=
  ((manaColorsPaid before after ++ assistColors g g.fresh).eraseDups).length

def recordCastColors (before : Game) (colors : Nat) (after : Game) : Game :=
  let faceUp : Int := if before.down.any (·.1 == before.fresh) then 0 else 1
  { after with
    ext := fun tag =>
      if tag = castColorTag then after.ext tag ++ [[(before.fresh : Int), (colors : Int), faceUp]]
      else after.ext tag }

@[simp] theorem recordCastColors_objs (before after : Game) (colors : Nat) :
    (recordCastColors before colors after).objs = after.objs := rfl

@[simp] theorem recordCastColors_evs (before after : Game) (colors : Nat) :
    (recordCastColors before colors after).evs = after.evs := rfl

/-- 601.2: priority and timing (117.1a, 307.1) apply unless an effect lets pl cast it now
(608.2g: during a resolution, timing permissions are ignored) -/
def cast (cost : Nat → Cost) (sorc : Nat → Bool) (mainPhase : Bool) (c : CS) (pl i : Nat) : CS :=
  if seatAllowed c.ps.s.g c.ps.holder pl = false ∧ freeFor c.ps.s.g pl i = false then c else
  match findCast c.ps.s.g pl i with
  | none => c
  | some o =>
    if freeFor c.ps.s.g pl i = false ∧ mayCast (sorc o.p.name) mainPhase (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false then c else
    match spellPay c pl i o (cost o.p.name) with
    | none => c
    | some p' =>
      let g' := recordCastColors c.ps.s.g (castPaymentColors c.ps.s.g (c.pools.getD pl {}) p') (toStack c.ps.s.g o (some pl))
      { ps := { c.ps with s := { c.ps.s with g := g', stack := (c.ps.s.g.fresh, 0) :: c.ps.s.stack },
                           passes := 0 },
        pools := c.pools.set pl p', snow := snowAfter c pl (cost o.p.name).snowS }

/-- 112.2: the successful cast assigns control to the caster. Ownership
still follows the card, including casts permitted from another player's zone. -/
theorem cast_caster (cost sorc mp) (c : CS) (player card : Nat) :
    let after := (cast cost sorc mp c player card).ps.s.g
    after.fresh ≠ c.ps.s.g.fresh →
      ∃ source spell, findCast c.ps.s.g player card = some source ∧ spell ∈ after.objs ∧
        spell.p.id = c.ps.s.g.fresh ∧ spell.zone = .stack ∧
        spell.owner = source.owner ∧ spell.p.ctrl = player := by
  dsimp only
  unfold cast
  split
  · simp
  split
  · simp
  rename_i source found
  split
  · simp
  split
  · simp
  intro _
  exact ⟨source, stackCard c.ps.s.g source (some player), found,
    by simp [toStack], rfl, rfl, rfl, rfl⟩

theorem findLast_spec (g : Game) (pl i : Nat) (o : GO) (h : findLast g pl i = some o) :
    o ∈ g.objs ∧ o.p.id = i ∧ o.zone = .exile := by
  unfold findLast at h
  dsimp only at h
  split at h
  · have member := List.mem_of_find?_eq_some h
    have selected := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at selected
    exact ⟨member, selected.1.1, selected.1.2⟩
  · cases h

theorem findCast_spec (g : Game) (pl i : Nat) (o : GO) (h : findCast g pl i = some o) :
    o ∈ g.objs ∧ o.p.id = i ∧ o.zone ≠ .stack ∧ o.zone ≠ .battlefield := by
  unfold findCast at h; split at h
  · rename_i ho; cases h
    have := List.mem_of_find?_eq_some ho; have hp := List.find?_some ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨this, hp.1.1, by rw [hp.1.2]; simp, by rw [hp.1.2]; simp⟩
  · split at h
    · rename_i hf; cases h
      unfold findFree at hf; split at hf
      · have := List.mem_of_find?_eq_some hf; have hp := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
        exact ⟨this, hp.1.1, hp.1.2, hp.2.1⟩
      · cases hf
    · split at h
      · rename_i hl; cases h
        obtain ⟨a, b, c⟩ := findLast_spec g pl i o hl
        exact ⟨a, b, by rw [c]; simp, by rw [c]; simp⟩
      · obtain ⟨a, b, c, _⟩ := findGyc_spec g pl i o h
        exact ⟨a, b, by rw [c]; simp, by rw [c]; simp⟩

/-- 702.26b (R32): what can be cast is never a phased-out permanent -/
theorem findCast_nph (g : Game) (pl i : Nat) (o : GO) (h : findCast g pl i = some o) : o.zone ≠ .phased := by
  unfold findCast at h; split at h
  · rename_i ho; cases h
    have hp := List.find?_some ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.1.2]; simp
  · split at h
    · rename_i hf; cases h
      unfold findFree at hf; split at hf
      · have hp := List.find?_some hf
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
        exact hp.2.2
      · cases hf
    · split at h
      · rename_i hl; cases h
        obtain ⟨_, _, c⟩ := findLast_spec g pl i o hl
        rw [c]; simp
      · obtain ⟨_, _, c, _⟩ := findGyc_spec g pl i o h
        rw [c]; simp

theorem findCast_of_hand (g : Game) (pl i : Nat) (o : GO) (h : findHand g pl i = some o) : findCast g pl i = some o := by
  unfold findCast; rw [h]

/-- without a free or lasting permission, casting finds exactly the hand card -/
theorem findCast_hand (g : Game) (pl i : Nat) (h : g.fcast = []) (hl : g.lcast = [])
    (he : g.ext 10 = []) (adventure : adventureFor g pl i = false)
    (prepared : preparedFor g pl i = false) :
    findCast g pl i = findHand g pl i := by
  simp only [findCast, findFree, freeFor, findLast, lastFor, findGyc, gycFor, h, hl, he,
    adventure, prepared, List.any_nil, Bool.false_and, Bool.or_self, Bool.and_false,
    Bool.false_eq_true, if_false]
  cases findHand g pl i <;> simp

/-! ## Theorems (all states, all cards) -/

/-- 117.1a: only the priority holder can change the game by casting. -/
theorem cast_needs_priority (cost sorc m) (c : CS) (pl i : Nat) (h : seatAllowed c.ps.s.g c.ps.holder pl = false) (hf : freeFor c.ps.s.g pl i = false) :
    cast cost sorc m c pl i = c := by unfold cast; rw [if_pos ⟨h, hf⟩]

/-- 727: an unpayable cast changes nothing. -/
theorem cast_unpaid (cost sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o) (hp : payS c pl (cost o.p.name) = none) :
    cast cost sorc m c pl i = c := by
  unfold cast; split
  · rfl
  · rw [findCast_of_hand _ _ _ _ hf]; simp only; split
    · rfl
    · rw [spellPay_findHand _ _ _ _ _ hf, hp]

/-- 107.4f and 601.2h: a plain cast cannot omit Phyrexian symbols from
payment. Even before other symbols are counted, insufficient mana rolls it back. -/
theorem cast_phy_short (cost sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o)
    (h : (c.pools.getD pl {}).total < (cost o.p.name).phy.total) :
    cast cost sorc m c pl i = c := by
  apply cast_unpaid cost sorc m c pl i o hf
  unfold payS
  split
  · exact pay_allMana_phy_short _ _ h
  · rfl

/-- 307.1: a sorcery-speed spell can't be cast with a non-empty stack. -/
theorem cast_sorcery_stack (cost sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o) (hs : sorc o.p.name = true) (hne : c.ps.s.stack ≠ [])
    (hfr : freeFor c.ps.s.g pl i = false) :
    cast cost sorc m c pl i = c := by
  unfold cast; split
  · rfl
  · rw [findCast_of_hand _ _ _ _ hf]; simp only
    have : c.ps.s.stack.isEmpty = false := by cases h : c.ps.s.stack <;> simp_all
    rw [if_pos ⟨hfr, by simp [mayCast, hs, this]⟩]

/-- success: the new stack object is on top, the caster keeps priority (117.3c), the
pool paid exactly the cost (601.2h), and a hand->stack zone event names the new id. -/
theorem cast_ok (cost sorc m) (c : CS) (pl i : Nat) (o : GO) (p' : Mana)
    (hh : c.ps.holder = pl) (hf : findHand c.ps.s.g pl i = some o)
    (ht : mayCast (sorc o.p.name) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = true)
    (hp : payS c pl (cost o.p.name) = some p') :
    let c' := cast cost sorc m c pl i
    c'.ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack ∧ c'.ps.holder = pl ∧
    p'.total + (cost o.p.name).allMana.colored.total + ((cost o.p.name).allMana.generic + (cost o.p.name).allMana.snowS) = (c.pools.getD pl {}).total ∧
    Event.zone o.p.id c.ps.s.g.fresh .hand .stack ∈ c'.ps.s.g.evs := by
  simp only
  have hz : o.zone = .hand := by
    have hp := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1.2
  unfold cast; rw [if_neg (by simp [hh]), findCast_of_hand _ _ _ _ hf]; simp only
  rw [if_neg (by simp [ht]), spellPay_findHand _ _ _ _ _ hf, hp]; simp only
  refine ⟨trivial, hh, pay_conserves _ _ _ (payS_pay hp), ?_⟩
  simp [toStack, hz]

end CR.Gm

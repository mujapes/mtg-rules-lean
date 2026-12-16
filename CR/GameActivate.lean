import CR.GameLand
import CR.GameCards
import CR.VisibilityCore
import CR.GameEff
import CR.GameFlashback
import CR.Commander
import CR.GameTap
import CR.UNowPT
import CR.PlayerCtrGame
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

/-- item 3 (R32): a GENERIC additional activation cost part (extension point): when it can be paid
(ok: game before paying, payer, source, the objects the activation names, cs) and what paying does:
an in-place change of objects keeping id, zone, token flag, owner and controller (e.g. "tap an
untapped creature you control", "put a counter on", "remove a counter from another permanent").
Every activation invariant is proved once for all of them; a new cost part = a leaf module. -/
structure XCost where
  ok : Game → Nat → Nat → List Nat → Bool := fun _ _ _ _ => true
  h : Game → Nat → Nat → List Nat → GO → GO := fun _ _ _ _ o => o
  hh : ∀ g pl src cs o, (h g pl src cs o).p.id = o.p.id ∧ (h g pl src cs o).zone = o.zone ∧ (h g pl src cs o).token = o.token ∧
    (h g pl src cs o).owner = o.owner ∧ (h g pl src cs o).p.ctrl = o.p.ctrl := by intro _ _ _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

structure Ab where
  mana  : Cost
  tapC  : Bool := false        -- {T} in the cost
  sorc  : Bool := false        -- activate only as a sorcery
  crew  : Option Nat := none   -- 702.122a crew N: tap other untapped creatures you control, total power ≥ N
  perTurn : Option Nat := none -- 602.5b: "activate only once/N times each turn"
  untapC : Bool := false       -- 107.6 (R17): {Q} in the cost: untap this permanent (302.6 for creatures)
  ctrC : List (Nat × Nat) := []   -- 107.14/107.17a (R17): remove n counters of kind k from yourself, (k, n) each
  loy : Option Int := none   -- 606.4 (R26, GAPS 322): loyalty cost [+N]/[−N]/[0] (none = not a loyalty ability)
  sacC : Bool := false       -- 602.2b/701.21a (R29, GAPS 334): "sacrifice this permanent" in the cost
  discC : Bool := false      -- 602.2b/701.9a (R30, GAPS 334): "discard this card" in the cost; the ability functions only in its owner's hand (113.6m)
  once : Bool := false       -- 702.177a exhaust (R30, GAPS 337 (2)): "activate only once" (game-long, per object: a new object is a new id, 400.7)
  pup : Option Cost := none   -- 702.193a power-up (R31, GAPS 340 (2)): the permanent's mana cost (card data): the cost is reduced by it while the permanent entered this turn (actCost)
  one : Bool := false   -- 702.184a station (R31, GAPS 338 (1)): the crew-type cost taps exactly ONE other untapped creature
  xc : Option XCost := none   -- item 3 (R32): a generic additional cost part (XCost), paid after the others
  sacO : Option (Game → Nat → Nat → List Nat → Bool) := none   -- item 3 (R32): "sacrifice [chosen permanents]" in the cost: the chosen objects cs must satisfy this (card data: "a creature", "two artifacts", ...); each must be a permanent the payer controls other than the source; they are sacrificed (701.21a) as the cost is paid
  forecast : Bool := false    -- 702.57b: reveal this hand card as a cost
  zk : Nat := 0   -- W2c (113.6b/113.6j): where an ability of a card that is not on the battlefield functions and what its cost does to the card: 0 = its owner's hand, "discard this card" in the cost (R30: cycling, transmute, reinforce); 1 = its owner's graveyard, "exile this card from your graveyard" in the cost (scavenge 702.97a, embalm 702.128a, eternalize 702.129a, encore 702.141a); 2 = its owner's hand, the card stays there (revealed: ninjutsu 702.49a, forecast 702.57a); 3 = its owner's graveyard, the card stays there (unearth 702.84a: its effect moves it); 4 = a face-up command-zone ability that leaves its source in command

  xMana : Nat := 0    -- number of generic {X} symbols in the activation cost

def activationXChoiceTag : Nat := 164

/-- The announced entry is the pending record before the ability itself
is added to the stack. An old entry with the same source and slot cannot
supply its proposal to a new activation. -/
def activationProposal (s : WG) (src slot : Nat) : Option Nat := do
  let (uid, key, _) ← s.etg.head?
  let ability := (src, 2 * slot + 1)
  if uid + 1 == s.efresh && key == ability &&
      s.stack.count ability < s.etg.countP (fun row => row.2.1 == ability) then some uid
  else none

def chosenActivationX (s : WG) (player src slot : Nat) (a : Ab) : Nat :=
  if a.xMana == 0 then 0 else
    ((activationProposal s src slot).bind fun uid =>
      ((s.g.ext activationXChoiceTag).find? fun row =>
        row.take 4 == [(uid : Int), (player : Int), (src : Int), (slot : Int)]).bind fun row =>
          row[4]?.map Int.toNat).getD 0

private def activationManaX (s : WG) (player src slot : Nat) (a : Ab) : Cost :=
  { a.mana with generic := a.mana.generic + a.xMana * chosenActivationX s player src slot a }

/-- Configured changes to the mana part of an activated ability's cost. -/
structure ActivationManaTerms where
  increase : Nat := 0
  reduction : Nat := 0
  anyType : Bool := false

def activationManaTag : Nat := 198

/-- A missing source, slot, or payer matches every value. The time
column is the last cleanup count in which the modifier is active. -/
def installActivationManaTerms (g : Game) (source slot payer : Option Nat)
    (terms : ActivationManaTerms) (through : Option Nat) : Game :=
  let encode := fun id : Option Nat => (id.map Int.ofNat).getD (-1)
  let row := [encode source, encode slot, encode payer, (terms.increase : Int),
    (terms.reduction : Int), if terms.anyType then 1 else 0, encode through]
  { g with ext := fun tag => if tag = activationManaTag then g.ext tag ++ [row] else g.ext tag }

def activationManaTerms (g : Game) (player source slot : Nat) : ActivationManaTerms :=
  (g.ext activationManaTag).foldl (fun terms row =>
    match row with
    | [sourceId, slotId, payer, increase, reduction, anyType, through] =>
      let selects := fun (selector : Int) (actual : Nat) =>
        decide (selector < 0) || selector == (actual : Int)
      if selects sourceId source && selects slotId slot && selects payer player && lsLive g through then
        ⟨terms.increase + increase.toNat, terms.reduction + reduction.toNat, terms.anyType || anyType != 0⟩
      else terms
    | _ => terms) {}

private def adjustActivationMana (terms : ActivationManaTerms) (cost : Cost) : Cost :=
  let reduced := totalCost cost 0 terms.reduction
  if terms.anyType then anyTypeCost reduced else reduced

def handActivationCost (s : WG) (player src slot : Nat) (a : Ab) : Cost :=
  let terms := activationManaTerms s.g player src slot
  adjustActivationMana terms (totalCost (activationManaX s player src slot a) terms.increase 0)

/-- Record a paid variable value by fresh stack-entry id. -/
def recordActivationX (s : WG) (player src slot : Nat) (a : Ab) : List (Nat × Nat) :=
  if a.xMana == 0 then s.eActivationX else
    match activationProposal s src slot with
    | some uid => (uid, chosenActivationX s player src slot a) :: s.eActivationX
    | none => s.eActivationX


/-- 606.4-606.6 (R26, GAPS 322): a loyalty cost can be paid: removing N loyalty counters needs at
least N on the permanent (adding or {0} always can) -/
def loyOK (o : GO) : Option Int → Bool
  | none => true
  | some n => decide (0 ≤ (o.p.loyalty : Int) + n)

/-- R13 (item 2, 306.5b + 122.1 + 614.1a): the loyalty counter kind as an EVENT code (counters-removed events,
row pattern 15). The store stays Perm.loyalty; kind code 4 is reserved for it (CK codes 0-3 and 100+ are the
kind-coded store, SBAP1). -/
def loyCK : Nat := 4

/-- R10 (item 2, 606.4 + 614.1 / 614.16, HOLES R9): a loyalty cost that PUTS counters is a counter event offered
to the one replacement step (doubling it, replacing it by nothing); the cost still counts as paid. R13: a cost
that REMOVES counters ({-N}) is a counters-removed event (Prim.unctr src loyCK N, row pattern 15) offered to the
same step. A result naming another permanent or kind is not applied (OWN CALL) -/
def loyAmt (g : Game) (src : Nat) (n : Int) : Int :=
  if 0 < n then
    match ReplGame.replG g (.prim src (.loy src n.toNat)) with
    | none => 0
    | some (.prim _ (.loy t m)) => if t = src then (m : Int) else n
    | some _ => n
  else if n < 0 then
    match ReplGame.replG g (.prim src (.unctr src loyCK (-n).toNat)) with
    | none => 0
    | some (.prim _ (.unctr t k m)) => if t = src ∧ k = loyCK then -(m : Int) else n
    | some _ => n
  else n

/-- 606.4: paying the loyalty cost puts or removes counters. Only a positive
placement that survives replacement renews the loyalty counter timestamp. -/
def loyG (g : Game) (src : Nat) : Option Int → Game
  | none => g
  | some n =>
    let amount := loyAmt g src n
    let paid := onObj g src (fun x => { x with
      p := { x.p with loyalty := ((x.p.loyalty : Int) + amount).toNat } })
    if 0 < amount ∧ present g src = true then stampSpecialCounter paid src .loyalty else paid

theorem loyG_objs (g : Game) (src : Nat) (n : Int) :
    (loyG g src (some n)).objs = (onObj g src (fun x => { x with
      p := { x.p with loyalty := ((x.p.loyalty : Int) + loyAmt g src n).toNat } })).objs := by
  simp only [loyG]
  split <;> rfl

theorem loyG_fresh_le (g : Game) (src : Nat) (l : Option Int) : g.fresh ≤ (loyG g src l).fresh := by
  cases l with
  | none => exact Nat.le_refl _
  | some n =>
    simp only [loyG]
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

theorem loyG_timestamp (g : Game) (src : Nat) (n : Int) (positive : 0 < loyAmt g src n)
    (hasSource : present g src = true) :
    (loyG g src (some n)).fresh = g.fresh + 1 ∧
      (loyG g src (some n)).ext counterStampTag =
        [Int.ofNat src, SpecialCounterKind.loyalty.key, Int.ofNat g.fresh] ::
          (g.ext counterStampTag).filter
            (fun row => row.take 2 != [Int.ofNat src, SpecialCounterKind.loyalty.key]) := by
  simp only [loyG, if_pos (And.intro positive hasSource)]
  exact stampSpecialCounter_record (onObj g src (fun x => { x with
      p := { x.p with loyalty := ((x.p.loyalty : Int) + loyAmt g src n).toNat } })) src .loyalty

theorem loyG_idz (g : Game) (src : Nat) (l : Option Int) :
    (loyG g src l).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  cases l with
  | none => rfl
  | some n => simp only [loyG_objs, onObj, List.map_map]; apply List.map_congr_left; intro o _; simp only [Function.comp]; split <;> rfl

theorem loyG_zt (g : Game) (src : Nat) (l : Option Int) :
    (loyG g src l).objs.map (fun o => (o.zone, o.token)) = g.objs.map (fun o => (o.zone, o.token)) := by
  cases l with
  | none => rfl
  | some n => simp only [loyG_objs, onObj, List.map_map]; apply List.map_congr_left; intro o _; simp only [Function.comp]; split <;> rfl

theorem loyG_none (g : Game) (src : Nat) : loyG g src none = g := rfl

theorem loyG_fcast (g : Game) (src : Nat) (l : Option Int) : (loyG g src l).fcast = g.fcast := by
  cases l with
  | none => rfl
  | some n => simp only [loyG]; split <;> rfl

/-- 107.6 + 302.6: {Q} can be paid: the source is tapped, and a creature needs continuous control or haste -/
def untapOK (o : GO) : Bool :=
  o.p.tapped && (!o.p.isCreature || !o.p.has SB.Flag.sick || o.p.has SB.Flag.haste)

/-- 107.14/107.17a/118.3: remove the listed player counters in order; any shortfall = none (nothing paid) -/
def payCtrs (g : Game) (pl : Nat) : List (Nat × Nat) → Option Game
  | [] => some g
  | (k, n) :: r => match payPC g pl k n with
    | none => none
    | some g' => payCtrs g' pl r

/-- paying player counters changes only the player-counter field -/
theorem payCtrs_only (pl : Nat) : ∀ (l : List (Nat × Nat)) (g g' : Game), payCtrs g pl l = some g' →
    ∃ f, g' = { g with pctr := f }
  | [], g, g', h => by simp [payCtrs] at h; subst h; exact ⟨g.pctr, rfl⟩
  | (k, n) :: r, g, g', h => by
    simp only [payCtrs] at h
    split at h
    · simp at h
    · rename_i g1 h1
      obtain ⟨f, rfl⟩ := payCtrs_only pl r g1 g' h
      unfold payPC at h1
      cases hb : CR.PlayerCtrPay.payC (g.pctr pl) k n with
      | none => rw [hb] at h1; simp at h1
      | some b => rw [hb] at h1; simp at h1; subst h1; exact ⟨f, rfl⟩

def tapOK (o : GO) : Bool :=
  !o.p.tapped && (!o.p.isCreature || !o.p.has SB.Flag.sick || o.p.has SB.Flag.haste)

/-- tap each listed permanent in turn -/
def tapAll (g : Game) : List Nat → Game
  | [] => g
  | i :: is => tapAll (setTap g i true) is

/-- power of permanent i on the battlefield (0 if none) -/
def powOf (g : Game) (i : Nat) : Nat := ((findBf g i).map (·.p.power)).getD 0

def crewBanTag : Nat := 138

/-- A row is [crew member, source or -1, cleanup or -1]. Its source, if
specified, must still be on the battlefield. The restriction applies only
to a Vehicle's crew cost, leaving other uses of the tap-cost machinery alone. -/
def crewBlocked (g : Game) (vehicle member : Nat) : Bool :=
  (g.ext crewBanTag).any (fun row => match row with
    | [id, source, expiry] => id == (member : Int) && lsLive g expiry &&
        (source < 0 || (findBf g source.toNat).isSome)
    | _ => false) &&
  (findBf g vehicle).any (fun o =>
    (UNow.uNow g.tbase g o o.p.id).ty.subs.contains UNowPT.vehicleSubtype)

/-- 702.122a: cs pays "crew n" of src for pl: distinct other untapped creatures pl controls, total
power n or greater (summoning-sick creatures may crew: no {T} symbol, 302.6) -/
def crewOK (g : Game) (pl src n : Nat) (cs : List Nat) : Bool :=
  decide cs.Nodup && cs.all (fun i => i != src && !crewBlocked g src i &&
    (findBf g i).any fun o => o.p.ctrl == pl && o.p.isCreature && !o.p.tapped) &&
    decide (n ≤ (cs.map (powOf g)).sum)

/-- the creatures an activation taps for its crew cost (none if the ability has no crew cost) -/
def crewCs (a : Ab) (cs : List Nat) : List Nat := if a.crew.isSome then cs else []


/-- 704.5d (R29, GAPS 334; OWN CALL HOLES-FILLED R29-1): a token put into a graveyard or exile by a
cost ceases to exist; the cost removes it at once (the state-based check would remove it before
anyone gets priority, 117.5, and the activating player keeps priority, 117.3c) -/
def ceasedTok (x : GO) : Bool := x.token && (x.zone == .graveyard || x.zone == .exile)

def dropCeased (g : Game) : Game := { g with objs := g.objs.filter (fun x => !ceasedTok x) }

/-- 602.2b/601.2h + 701.21a (R29, GAPS 334): "sacrifice this permanent" as part of an activation
cost: the source goes to its owner's graveyard (exile with a finality counter, 122.1h) -/
def sacSelf (g : Game) (src : Nat) : Bool → Game
  | false => g
  | true => match findBf g src with
    | none => g
    | some o => match g.costZ src (finZ o) with   -- R9 (F): the cost move as the one step decided
      | none => g
      | some z => dropCeased (moveBf g src z)

theorem sacSelf_false (g : Game) (src : Nat) : sacSelf g src false = g := rfl

theorem sacSelf_fcast (g : Game) (src : Nat) (b : Bool) : (sacSelf g src b).fcast = g.fcast := by
  cases b
  · rfl
  · simp only [sacSelf]; split
    · rfl
    · split
      · rfl
      · simp only [dropCeased, moveBf]; split <;> rfl

theorem sacSelf_outside (g : Game) (src : Nat) (b : Bool) : (sacSelf g src b).outside = g.outside := by
  cases b
  · rfl
  · simp only [sacSelf]; split
    · rfl
    · split
      · rfl
      · simp only [dropCeased, moveBf]; split <;> rfl

theorem sacSelf_ctleffs (g : Game) (src : Nat) (b : Bool) : (sacSelf g src b).ctleffs = g.ctleffs := by
  cases b
  · rfl
  · simp only [sacSelf]; split
    · rfl
    · split
      · rfl
      · simp only [dropCeased, moveBf]; split <;> rfl

/-- every object after the sacrifice was an object of the plain battlefield move -/
theorem sacSelf_mem (g : Game) (src : Nat) (b : Bool) (x : GO) (hx : x ∈ (sacSelf g src b).objs) :
    x ∈ g.objs ∨ ∃ o z, findBf g src = some o ∧ x ∈ (moveBf g src z).objs ∧ ceasedTok x = false ∧ (z = .graveyard ∨ z = .exile) := by
  cases b
  · exact .inl hx
  · simp only [sacSelf] at hx; split at hx
    · exact .inl hx
    · rename_i o ho
      split at hx
      · exact .inl hx
      · rename_i z hz
        simp only [dropCeased, List.mem_filter, Bool.not_eq_true'] at hx
        exact .inr ⟨o, z, ho, hx.1, hx.2, Game.costZ_ge _ _ _ _ hz (by unfold finZ; split <;> simp)⟩

/-- a token put into a hand ceases to exist (111.7, 704.5d), here at once -/
def dropTok (g : Game) : Game := { g with objs := g.objs.filter (fun x => !(x.token && x.zone == .hand)) }

/-- R33 (b): "return a permanent you control to its owner's hand" as a cast cost part (web-slinging 702.188a,
sneak 702.190a): permanent src to its owner's hand as a new object (400.7), tokens then cease (704.5d) -/
def retBf (g : Game) (src : Nat) : Game :=
  match findBf g src with
  | none => g
  | some _ => dropTok (moveBf g src .hand)

def retAll (g : Game) (l : List Nat) : Game := l.foldl retBf g

theorem retBf_fcast (g : Game) (src : Nat) : (retBf g src).fcast = g.fcast := by
  simp only [retBf]; split
  · rfl
  · simp only [dropTok, moveBf]; split <;> rfl
theorem retBf_outside (g : Game) (src : Nat) : (retBf g src).outside = g.outside := by
  simp only [retBf]; split
  · rfl
  · simp only [dropTok, moveBf]; split <;> rfl
theorem retBf_ctleffs (g : Game) (src : Nat) : (retBf g src).ctleffs = g.ctleffs := by
  simp only [retBf]; split
  · rfl
  · simp only [dropTok, moveBf]; split <;> rfl
theorem retBf_mem (g : Game) (src : Nat) (x : GO) (hx : x ∈ (retBf g src).objs) :
    x ∈ g.objs ∨ (x ∈ (moveBf g src .hand).objs ∧ (x.token && x.zone == .hand) = false) := by
  simp only [retBf] at hx; split at hx
  · exact .inl hx
  · simp only [dropTok, List.mem_filter, Bool.not_eq_true'] at hx
    exact .inr ⟨hx.1, hx.2⟩
theorem retAll_fcast : ∀ (l : List Nat) (g : Game), (retAll g l).fcast = g.fcast
  | [], _ => rfl
  | i :: l, g => (retAll_fcast l (retBf g i)).trans (retBf_fcast g i)
theorem retAll_outside : ∀ (l : List Nat) (g : Game), (retAll g l).outside = g.outside
  | [], _ => rfl
  | i :: l, g => (retAll_outside l (retBf g i)).trans (retBf_outside g i)
theorem retAll_ctleffs : ∀ (l : List Nat) (g : Game), (retAll g l).ctleffs = g.ctleffs
  | [], _ => rfl
  | i :: l, g => (retAll_ctleffs l (retBf g i)).trans (retBf_ctleffs g i)
theorem retBf_evs (g : Game) (src : Nat) : g.evs.length ≤ (retBf g src).evs.length := by
  simp only [retBf]; split
  · exact Nat.le_refl _
  · simp only [dropTok, moveBf]; split <;> simp
theorem retAll_evs : ∀ (l : List Nat) (g : Game), g.evs.length ≤ (retAll g l).evs.length
  | [], _ => Nat.le_refl _
  | i :: l, g => Nat.le_trans (retBf_evs g i) (retAll_evs l _)

/-- 702.177a (R30, GAPS 337 (2)): ability k of object src was activated as an "only once" ability -/
def exhDone (g : Game) (src k : Nat) : Bool := g.exh.any (fun e => e.2.1 == src && e.2.2.1 == k)

/-- the ledger entry an "only once" activation writes -/
def exhMark (g : Game) (pl src k : Nat) : Bool → Game
  | false => g
  | true => { g with exh := (pl, src, k, g.cleanups) :: g.exh }

theorem exhMark_objs (g : Game) (pl src k : Nat) (b : Bool) : (exhMark g pl src k b).objs = g.objs := by cases b <;> rfl
theorem exhMark_fcast (g : Game) (pl src k : Nat) (b : Bool) : (exhMark g pl src k b).fcast = g.fcast := by cases b <;> rfl

/-- Entry data travels with the source move's temporary cost row. -/
def activationEntryRow (g : Game) (source : Nat) : List Int :=
  ((g.ext costTag).find? (fun row => row.take 3 == [1, Int.ofNat source, 2])).getD []

def activationEntryInput (g : Game) (o : GO) : Game :=
  let row := activationEntryRow g o.p.id
  let ext tag := if tag = entTag then
    g.ext tag ++ [[Int.ofNat o.p.id, row.getD 3 0, row.getD 4 0, row.getD 5 0, row.getD 6 0]]
    else g.ext tag
  { g with ext }

def finishActivationEntry (before : Game) (o : GO) (after : Game) : Game :=
  let controller := (activationEntryRow before o.p.id).getD 7 0 |>.toNat
  let ext tag := if tag = entTag then before.ext tag else
    if tag = lsTag && 0 < controller then
      after.ext tag ++ [[Int.ofNat before.fresh, 2, 0, Int.ofNat (controller - 1),
        Int.ofNat before.fresh, -1, 0, Int.ofNat before.fresh, -1]]
    else after.ext tag
  { after with ext }

/-- A temporary source-cost row records a reveal prescribed by the selected
replacement. Only a completed move to the library exposes the new identity. -/
def revealActivationDiscard (before moved : Game) (z : Zone) : Game :=
  let reveals := if z = .library then
    match moved.evs[before.evs.length]? with
    | some (.zone source card .hand .library) =>
      if (before.ext costTag).contains [3, Int.ofNat source] then moved.rvl ++ [(card, none)]
      else moved.rvl
    | _ => moved.rvl
    else moved.rvl
  { moved with rvl := reveals }

theorem revealActivationDiscard_same (g : Game) (z : Zone) :
    revealActivationDiscard g g z = g := by
  have absent : g.evs[g.evs.length]? = none := by simp
  simp [revealActivationDiscard, absent]

theorem revealActivationDiscard_library (before moved : Game) (source card : Nat)
    (discarded : moved.evs[before.evs.length]? = some (.zone source card .hand .library))
    (revealed : (before.ext costTag).contains [3, Int.ofNat source] = true) :
    (revealActivationDiscard before moved .library).rvl = moved.rvl ++ [(card, none)] := by
  simp only [revealActivationDiscard, if_pos rfl, discarded, revealed, ite_true]

def moveActivationSource (g : Game) (q : GO → Bool) (z : Zone) : Game :=
  if z = .battlefield then
    match g.objs.find? q with
    | some o =>
      if o.p.nonperm then g
      else finishActivationEntry g o (toBf (activationEntryInput g o) o)
    | none => g
  else revealActivationDiscard g (moveFirst q z g) z

theorem moveActivationSource_other (g : Game) (q : GO → Bool) (z : Zone)
    (other : z ≠ .battlefield) (notLibrary : z ≠ .library) :
    moveActivationSource g q z = moveFirst q z g := by
  simp [moveActivationSource, revealActivationDiscard, other, notLibrary]

theorem moveActivationSource_cases (g : Game) (q : GO → Bool) (z : Zone) :
    moveActivationSource g q z = g ∨ moveActivationSource g q z = revealActivationDiscard g (moveFirst q z g) z ∨
      ∃ o ∈ g.objs, q o = true ∧
        moveActivationSource g q z = finishActivationEntry g o (toBf (activationEntryInput g o) o) := by
  unfold moveActivationSource
  split
  · split
    · rename_i o found
      split
      · exact .inl rfl
      · exact .inr (.inr ⟨o, List.mem_of_find?_eq_some found, List.find?_some found, rfl⟩)
    · exact .inl rfl
  · exact .inr (.inl rfl)

/-- 701.9a (R30, GAPS 334): discarding the source card as a cost: it goes from its owner's hand to
the graveyard as a new object (400.7). The query excludes stack objects (like EffI.first) -/
def discSelf (g : Game) (pl src : Nat) : Game :=
  match g.sourceCostZ src .graveyard with   -- R10 (item 2): the discard cost as the one step decided (cost record ext 93)
  | none => g
  | some z => recordDiscard g (moveActivationSource g (fun o => o.zone != .stack && (o.p.id == src && isZ .hand pl o)) z) pl src

/-- 602.2 + 113.6m/113.6j (R30, GAPS 334): an ability with "discard this card" in its cost
(cycling 702.29a, transmute 702.53a, reinforce 702.77a, ...) is activated from its owner's hand:
the player has priority, the card is in their hand, the ability is a discard-self ability, timing
(602.5d), the mana is paid (601.2g-h) and the card is discarded; one stack entry, no permanent
cost parts ({T}, {Q}, crew, loyalty, sacrifice, counters can't be paid from the hand: refused) -/
-- the hand path's shape check: discard-self and no permanent-only cost part
def handOK (a : Ab) : Bool :=
  a.discC && !a.tapC && !a.untapC && a.crew.isNone && a.loy.isNone && !a.sacC && a.ctrC.isEmpty

/-- W2c: no cost part that only a permanent can pay ({T}, {Q}, crew, loyalty, sacrifice it, its counters) -/
def permFree (a : Ab) : Bool := !a.tapC && !a.untapC && a.crew.isNone && a.loy.isNone && !a.sacC && a.ctrC.isEmpty

/-- W2c (113.6b, 113.6j, 113.6m): the ability functions where the card o is: in the hand as a discard-self
ability (zk 0, R30) or a hand ability keeping the card (zk 2), in the graveyard (zk 1, 3),
or a face-up command-zone source (zk 4, checked by findHG). -/
def zoneOK (a : Ab) (o : GO) : Bool :=
  if a.zk = 1 ∨ a.zk = 3 then o.zone == .graveyard && !a.discC && permFree a
  else if a.zk = 2 then o.zone == .hand && !a.discC && permFree a
  else if a.zk = 4 then o.zone == .command && !a.discC && permFree a &&
    a.xc.isNone && a.sacO.isNone && a.pup.isNone && !a.once && !a.one
  else o.zone == .hand && handOK a

def findCommandAbility (g : Game) (pl src : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == src && o.zone == .command &&
    (o.emblem || o.p.nontrad) && o.p.ctrl == pl && !downNow g src

/-- The source of an off-battlefield activation. In command, use the
controller and require a face-up object whose abilities function there. -/
def findHG (g : Game) (pl src : Nat) : Option GO :=
  match findHand g pl src with
  | some o => some o
  | none =>
    (g.objs.find? (fun o => o.p.id == src && isZ .graveyard pl o)).orElse fun _ =>
      findCommandAbility g pl src

/-- W2c: what the cost does to the card: discarded (zk 0, to the graveyard), exiled from the graveyard
(zk 1), nothing (zk 2, 3, 4: the query names no object, moveFirst changes nothing) -/
def selfP (a : Ab) (pl src : Nat) : GO → Bool := fun o => o.p.id == src &&
  (if a.zk = 1 then isZ .graveyard pl o else if (a.zk = 2 ∨ a.zk = 3) ∨ a.zk = 4 then false else isZ .hand pl o)
def selfQ (a : Ab) (pl src : Nat) : GO → Bool := fun o => o.zone != .stack && selfP a pl src o
def selfZ (a : Ab) : Zone := if a.zk = 1 then .exile else .graveyard

/-- Remember the hand identity and the point at which it was revealed.
The next non-upkeep step ends the public view. -/
def revealForecast (g : Game) (source : Nat) : Game :=
  { g with ext := fun tag =>
      if tag = forecastRevealTag then [(source : Int), (g.evs.length : Int)] ::
        (g.ext tag).filter (fun row => row.head? != some (source : Int))
      else g.ext tag }

def selfCost (a : Ab) (g : Game) (pl src : Nat) : Game :=
  if a.forecast && a.zk == 2 then revealForecast g src else
  match g.sourceCostZ src (selfZ a) with   -- R10 (item 2): discard / exile cost as the one step decided (ext 93)
  | none => g
  | some z => recordDiscard g (moveActivationSource g (selfQ a pl src) z) pl src

/-- R10: a property of the game and of every first-match move holds after the cost's move of the card -/
theorem selfCost_ind (P : Game → Prop) (a : Ab) (g : Game) (pl src : Nat) (h0 : P g)
    (h1 : ∀ z, P (recordDiscard g (moveActivationSource g (selfQ a pl src) z) pl src)) (revealed : P (revealForecast g src)) :
    P (selfCost a g pl src) := by
  unfold selfCost; split
  · exact revealed
  split
  · exact h0
  · exact h1 _

theorem selfCost_disc (a : Ab) (g : Game) (pl src : Nat) (h : a.zk = 0) : selfCost a g pl src = discSelf g pl src := by
  simp [selfCost, selfZ, discSelf, h]
  cases g.sourceCostZ src .graveyard with
  | none => rfl
  | some z => dsimp only; congr 2; funext o; simp [selfQ, selfP, h]

def handAct (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat) : CS :=
  match findHG c.ps.s.g pl src with
  | none => c
  | some o =>
    match (abil o)[k]? with
    | none => c
    | some a =>
      if !zoneOK a o || !mayCast a.sorc m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty then c else
      match payS c pl (handActivationCost c.ps.s pl src k a) with
      | none => c
      | some p' =>
        { ps := { c.ps with s := { c.ps.s with g := selfCost a c.ps.s.g pl src, stack := (src, 2 * k + 1) :: c.ps.s.stack, eActivationX := recordActivationX c.ps.s pl src k a }, passes := 0 },
          pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS }

/-- every result of a hand activation is c or the generic tail -/
theorem handAct_cases (abil m) (c : CS) (pl src k : Nat) :
    handAct abil m c pl src k = c ∨ ∃ (a : Ab) (p' : Mana),
      handAct abil m c pl src k =
        { ps := { c.ps with s := { c.ps.s with g := selfCost a c.ps.s.g pl src, stack := (src, 2 * k + 1) :: c.ps.s.stack, eActivationX := recordActivationX c.ps.s pl src k a }, passes := 0 },
          pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS } := by
  unfold handAct
  split; · exact .inl rfl
  split; · exact .inl rfl
  rename_i a _
  split; · exact .inl rfl
  split; · exact .inl rfl
  rename_i p' _
  exact .inr ⟨a, p', rfl⟩


/-! ## 702.193 power-up (R31, GAPS 340 (2)): an activation cost reduced by the permanent's mana cost -/

/-- 702.193b/118.7: reduce cost k by the mana cost r: each coloured (and colourless) symbol of r
reduces the same symbol of k, any excess and r's generic reduce k's generic; {S} is not reduced -/
def redBy (k r : Cost) : Cost :=
  let ex := (r.colored.w - k.colored.w) + (r.colored.u - k.colored.u) + (r.colored.b - k.colored.b) +
            (r.colored.r - k.colored.r) + (r.colored.g - k.colored.g) + (r.colored.c - k.colored.c)
  { colored := { w := k.colored.w - r.colored.w, u := k.colored.u - r.colored.u, b := k.colored.b - r.colored.b,
                 r := k.colored.r - r.colored.r, g := k.colored.g - r.colored.g, c := k.colored.c - r.colored.c },
    generic := k.generic - (r.generic + ex), snowS := k.snowS, phy := k.phy }

/-- 702.193a "if this permanent entered this turn": a zone event onto the battlefield (or a token
creation) naming src among this turn's events (Game.tst, 500.1/514.2) -/
def enteredTurn (g : Game) (src : Nat) : Bool :=
  (g.evs.drop g.tst).any fun e => match e with
    | .zone _ n _ .battlefield => n == src
    | .created o => o == src
    | _ => false

/-- the mana cost actually paid for ability a of src (702.193a: reduced while it entered this turn) -/
def actCost (g : Game) (src : Nat) (a : Ab) : Cost :=
  match a.pup with
  | some r => if enteredTurn g src then redBy a.mana r else a.mana
  | none => a.mana

/-- Add the selected generic mana to the ability's base cost before
checking any cost reduction. -/
def battlefieldActivationCost (s : WG) (player src slot : Nat) (a : Ab) : Cost :=
  let terms := activationManaTerms s.g player src slot
  let increased := totalCost (activationManaX s player src slot a) terms.increase 0
  adjustActivationMana terms (actCost s.g src { a with mana := increased })

/-- 702.184a (R31): the activation remembers which creatures its crew-type cost tapped (station reads
the tapped creature's power as it resolves) -/
def crewRec (g : Game) (src : Nat) (a : Ab) (cs : List Nat) : Game :=
  { g with crewd := if a.crew.isSome then (src, cs) :: g.crewd else g.crewd }

/-- Stations use the same tapping cost but are not crew abilities. Store
only the creatures paid for this crew instance, under its stack-entry id. -/
def recordCrewMembers (s : WG) (vehicle slot : Nat) (a : Ab) (members : List Nat) : List (Nat × List Nat) :=
  if a.crew.isSome && !a.one then
    match activationProposal s vehicle slot with
    | some uid => (uid, members) :: s.eCrewMembers
    | none => s.eCrewMembers
  else s.eCrewMembers

theorem crewRec_objs (g : Game) (src : Nat) (a : Ab) (cs : List Nat) :
    (crewRec g src a cs).objs = g.objs ∧ (crewRec g src a cs).fresh = g.fresh ∧ (crewRec g src a cs).pls = g.pls := by
  exact ⟨rfl, rfl, rfl⟩
/-- item 3 (R32): the permanents a "sacrifice [other permanents]" cost part sacrifices -/
def sacOs (a : Ab) (cs : List Nat) : List Nat := if a.sacO.isSome then cs else []

/-- 701.21a: sacrifice each of them (one at a time, as sacSelf does for the source) -/
def sacAll (g : Game) (l : List Nat) : Game := l.foldl (fun g i => sacSelf g i true) g

/-- the chosen permanents may pay: the card's condition, each controlled by the payer on the battlefield, none the source -/
def sacOOK (a : Ab) (g : Game) (pl src : Nat) (cs : List Nat) : Bool :=
  a.sacO.all fun q => q g pl src cs && decide cs.Nodup && cs.all (fun i => i != src && (findBf g i).any (·.p.ctrl == pl))

theorem sacAll_fcast : ∀ (l : List Nat) (g : Game), (sacAll g l).fcast = g.fcast
  | [], _ => rfl
  | i :: l, g => (sacAll_fcast l (sacSelf g i true)).trans (sacSelf_fcast g i true)
theorem sacAll_outside : ∀ (l : List Nat) (g : Game), (sacAll g l).outside = g.outside
  | [], _ => rfl
  | i :: l, g => (sacAll_outside l (sacSelf g i true)).trans (sacSelf_outside g i true)
theorem sacAll_ctleffs : ∀ (l : List Nat) (g : Game), (sacAll g l).ctleffs = g.ctleffs
  | [], _ => rfl
  | i :: l, g => (sacAll_ctleffs l (sacSelf g i true)).trans (sacSelf_ctleffs g i true)

/-- item 3 (R32): paying the generic cost part (objects changed in place) -/
def xPay (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) : Game :=
  match a.xc with
  | none => g
  | some x => { g with objs := g.objs.map (x.h g pl src cs) }

theorem xPay_none (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) (h : a.xc = none) : xPay a pl src cs g = g := by
  simp [xPay, h]

/-- every field but the objects is kept; the objects keep id, zone, token, owner, controller -/
theorem xPay_shape (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) :
    ∃ f : GO → GO, (xPay a pl src cs g) = { g with objs := g.objs.map f } ∧
      ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone ∧ (f o).token = o.token ∧ (f o).owner = o.owner ∧ (f o).p.ctrl = o.p.ctrl := by
  unfold xPay; split
  · exact ⟨fun o => o, by simp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rename_i x _; exact ⟨x.h g pl src cs, rfl, x.hh g pl src cs⟩

/-- 602.2 (R30): the battlefield path of an activation, source o found on the battlefield -/
def actBf (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) : CS :=
  if o.p.ctrl ≠ pl then c else
  match (abil o)[k]? with
  | none => c
  | some a =>
    if !mayCast (a.sorc || a.loy.isSome) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty then c else   -- 606.3: loyalty abilities at sorcery speed
    if (a.tapC && !tapOK o) || detained c.ps.s.g src || (a.untapC && !untapOK o) || !(a.crew.all fun n => crewOK c.ps.s.g pl src n cs) || !loyOK o a.loy || a.discC || (a.once && exhDone c.ps.s.g src k) || (a.one && cs.length != 1) || !(a.xc.all fun x => x.ok c.ps.s.g pl src cs) || !sacOOK a c.ps.s.g pl src cs then c else
    match payS c pl (battlefieldActivationCost c.ps.s pl src k a) with   -- 702.193a (R31)
    | none => c
    | some p' =>
    match payCtrs c.ps.s.g pl a.ctrC with
    | none => c
    | some g0 =>
      let g1 := xPay a pl src cs (crewRec (exhMark (sacAll (sacSelf (loyG (tapAll (if a.tapC then setTap g0 src true else if a.untapC then setTap g0 src false else g0) (crewCs a cs)) src a.loy) src a.sacC) (sacOs a cs)) pl src k a.once) src a cs)
      { ps := { c.ps with s := { c.ps.s with
          g := g1
          stack := (src, 2 * k + 1) :: c.ps.s.stack
          eActivationX := recordActivationX c.ps.s pl src k a
          eCrewMembers := recordCrewMembers c.ps.s src k a cs }, passes := 0 },
        pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS }

def activate (abil : GO → List Ab) (m : Bool) (c : CS) (pl src k : Nat) (cs : List Nat := []) : CS :=
  if seatAllowed c.ps.s.g c.ps.holder pl = false then c else
  match findBf c.ps.s.g src with
  | none => handAct abil m c pl src k
  | some o => actBf abil m c pl src k cs o

/-! ## Theorems (all states, all abilities) -/

theorem act_priority (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : seatAllowed c.ps.s.g c.ps.holder pl = false) : activate abil m c pl src k cs = c := by
  unfold activate actBf; rw [if_pos h]

/-- 302.6: a summoning-sick creature without haste can't use a {T} ability -/
theorem act_sick (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (ht : a.tapC = true) (hcr : o.p.isCreature = true) (hs : o.p.has SB.Flag.sick = true)
    (hh : o.p.has SB.Flag.haste = false) : activate abil m c pl src k cs = c := by
  unfold activate actBf; split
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
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · have : (a.tapC && !tapOK o) = true := by simp [tapOK, ht, htp]
      rw [if_pos (by rw [this]; rfl)]

/-- only the controller activates -/
theorem act_controller (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl ≠ pl) : activate abil m c pl src k cs = c := by
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp [hc]

/-- 602.2: an activation adds exactly one stack entry and no object (ids kept) -/
theorem act_one (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    activate abil m c pl src k cs = c ∨ (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack := by
  unfold activate actBf; split
  · exact Or.inl rfl
  · split
    · rcases handAct_cases abil m c pl src k with h | ⟨a, p', h⟩ <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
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

/-- the battlefield path's result (R30): taps, crew, loyalty, sacrifice, exhaust ledger, stack entry, pool -/
def actTail (c : CS) (pl src k : Nat) (cs : List Nat) (a : Ab) (g0 : Game) (p' : Mana) : CS :=
  let g1 := xPay a pl src cs (crewRec (exhMark (sacAll (sacSelf (loyG (tapAll (if a.tapC then setTap g0 src true else if a.untapC then setTap g0 src false else g0) (crewCs a cs)) src a.loy) src a.sacC) (sacOs a cs)) pl src k a.once) src a cs)
  { ps := { c.ps with s := { c.ps.s with
          g := g1
          stack := (src, 2 * k + 1) :: c.ps.s.stack
          eActivationX := recordActivationX c.ps.s pl src k a
          eCrewMembers := recordCrewMembers c.ps.s src k a cs }, passes := 0 },
    pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS }

/-- induction over the three shapes of an activation: nothing, the hand path, the battlefield path
(R30: one case split here, reused by the invariant proofs) -/
theorem activate_ind (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (P : CS → Prop) (h1 : P c)
    (h2 : P (handAct abil m c pl src k)) (h3 : ∀ a g0 p', payCtrs c.ps.s.g pl a.ctrC = some g0 → P (actTail c pl src k cs a g0 p')) :
    P (activate abil m c pl src k cs) := by
  unfold activate
  split; · exact h1
  split; · exact h2
  unfold actBf
  split; · exact h1
  split; · exact h1
  split; · exact h1
  split; · exact h1
  split; · exact h1
  split; · exact h1
  rename_i g0 hq
  exact h3 _ g0 _ hq

/-! ## 605 mana abilities: no stack, immediate -/

structure MAb where
  tapC : Bool := true
  out  : Mana
  delayed : Option (Nat × DOpt × (Event → Bool)) := none

/-- A mana ability has no stack entry. Its delayed instruction records
the controller and source from the successful activation itself. -/
def manaDelays (a : MAb) (src pl : Nat) (g : Game) : List DT :=
  match a.delayed with
  | none => g.dnew
  | some (ability, opts, pattern) =>
    g.dnew ++ [{ ctrl := pl, src, k := ability, dur := opts.dur, ref := opts.ref, born := g.evs.length, pat := pattern, tag := g.cleanups }]

/-- 605.3a/b: activated while the player has priority (or is paying a cost: `paying`);
it doesn't go on the stack and resolves immediately: the mana goes to the pool. -/
def activateMana (mab : GO → List MAb) (paying : Bool) (c : CS) (pl src k : Nat) : CS :=
  if seatAllowed c.ps.s.g c.ps.holder pl = false && !paying then c else
  match findBf c.ps.s.g src with
  | none => c
  | some o =>
    if o.p.ctrl ≠ pl then c else
    match (mab o)[k]? with
    | none => c
    | some a =>
      if (a.tapC && !tapOK o) || detained c.ps.s.g src then c else
      let g1 := if a.tapC then setTap c.ps.s.g src true else c.ps.s.g
      { ps := { c.ps with s := { c.ps.s with g := { g1 with dnew := manaDelays a src pl g1 } } },
        pools := c.pools.set pl ((c.pools.getD pl {}).add a.out),
        -- 107.4h (R23): mana from a snow source is recorded as snow; the old record is first capped by the pool
        snow := fun q => if q = pl then snowIn c pl + (if o.p.sup.testBit 1 then a.out.total else 0) else c.snow q }

theorem mana_delayed_controller (mab paying) (c : CS) (pl src k : Nat) (o : GO) (a : MAb)
    (priority : ¬(seatAllowed c.ps.s.g c.ps.holder pl = false ∧ paying = false))
    (source : findBf c.ps.s.g src = some o) (controller : o.p.ctrl = pl)
    (chosen : (mab o)[k]? = some a) (canPay : ((a.tapC && !tapOK o) || detained c.ps.s.g src) = false)
    (ability : Nat) (opts : DOpt) (pattern : Event → Bool)
    (instruction : a.delayed = some (ability, opts, pattern)) :
    let after := if a.tapC then setTap c.ps.s.g src true else c.ps.s.g
    (activateMana mab paying c pl src k).ps.s.g.dnew =
      after.dnew ++ [{ ctrl := pl, src, k := ability, dur := opts.dur, ref := opts.ref, born := after.evs.length, pat := pattern, tag := after.cleanups }] := by
  simp [activateMana, priority, source, controller, chosen, canPay, manaDelays, instruction]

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
    simp [this]

end CR.Gm

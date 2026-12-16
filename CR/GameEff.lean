import CR.Game
/-!
# Effect primitives on the combined game (card-independent; cards are data over these)

* 120.3c/e/h damage: marked on a creature, removes loyalty from a planeswalker and defense from a battle (event dmgObj); 120.3a to a player =
         life loss; 120.8 zero damage is no event
* 122.1  put / remove counters (plus-one, minus-one) — event ctr
* 119.3  gain / lose life — event lifeChg (0 = no event, 119.9)
* 608.2c instructions are followed in the order written; 608.2b an instruction whose
         object is gone does nothing (101.3)
A spell's effect = list of primitives, run before finishSpell (608.2n/608.3).
-/
namespace CR.Gm


def onObj (g : Game) (i : Nat) (f : GO → GO) : Game :=
  { g with objs := g.objs.map fun o => if o.p.id == i && o.zone == .battlefield then f o else o }

/-- Damage can mark a creature even when it is also a battle or planeswalker.
The compact creature-or-battle bit is sufficient for nonbattle planeswalkers. -/
def damageMarks (p : SB.Perm) : Bool :=
  if p.siege || p.battleNS then p.ctype.testBit SB.CT.creature
  else !p.pw || p.creatureOrBattle

/-- 120.3c/e/h: apply the appropriate damage results to a permanent. -/
def hurt (n : Nat) (p : SB.Perm) : SB.Perm :=
  { p with damage := if damageMarks p then p.damage + n else p.damage,
           loyalty := if p.pw then p.loyalty - n else p.loyalty,
           defense := if p.siege || p.battleNS then p.defense - n else p.defense }

/-- 120.3h: defense counters are removed for either kind of battle. -/
theorem hurt_battle_defense (n : Nat) (p : SB.Perm)
    (battle : (p.siege || p.battleNS) = true) :
    (hurt n p).defense = p.defense - n := by
  simp [hurt, battle]

@[simp] theorem hurt_id (n : Nat) (p : SB.Perm) : (hurt n p).id = p.id := rfl

theorem hurt_comm (n m : Nat) (p : SB.Perm) : hurt m (hurt n p) = hurt n (hurt m p) := by
  unfold hurt
  cases hp : p.pw <;> cases hs : p.siege <;> cases hb : p.battleNS <;>
    cases hc : p.creatureOrBattle <;> cases ht : p.ctype.testBit SB.CT.creature <;>
    simp [damageMarks, hp, hs, hb, hc, ht] <;> omega


def present (g : Game) (i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.zone == .battlefield


theorem dmgAt_present {g : Game} {i : Nat} (h : dmgAt g i = true) : present g i = true := by
  unfold dmgAt at h; unfold present
  obtain ⟨o, ho, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hc
  exact List.any_eq_true.mpr ⟨o, ho, by simp [hc.1.1, hc.1.2]⟩

theorem dmgAt_of_gone {g : Game} {i : Nat} (h : present g i = false) : dmgAt g i = false := by
  cases e : dmgAt g i
  · rfl
  · rw [dmgAt_present e] at h; cases h

/-- 122.1c: the permanent has at least one shield counter (Perm.ctrs, kind SB.CK.shield) -/
def shielded (p : SB.Perm) : Bool := p.ctrs.contains SB.CK.shield

/-- 122.1c + 615: damage that would be dealt to a permanent: one or more shield counters prevent ALL of it
and exactly one shield counter is removed (ruling: "more than one shield counter ... only one is removed");
otherwise the damage is dealt (hurt) -/
def hit (n : Nat) (p : SB.Perm) : SB.Perm :=
  if shielded p then { p with ctrs := p.ctrs.erase SB.CK.shield } else hurt n p

@[simp] theorem hit_id (n : Nat) (p : SB.Perm) : (hit n p).id = p.id := by unfold hit; split <;> rfl

/-- 122.1c: the permanent t on the battlefield has a shield counter -/
def shieldedAt (g : Game) (t : Nat) : Bool := g.objs.any fun o => o.p.id == t && o.zone == .battlefield && shielded o.p

/-- 122.1 (R17): n counters of kind k (Perm.ctrs code) added; 122.1b a keyword counter (kind CK.kw b)
gives the keyword: its kwc bit b is set -/
def addC (k n : Nat) (p : SB.Perm) : SB.Perm :=
  { p with ctrs := p.ctrs ++ List.replicate n k,
           kwc := if SB.CK.kwBase ≤ k then p.kwc ||| 2 ^ (k - SB.CK.kwBase) else p.kwc }

@[simp] theorem addC_id (k n : Nat) (p : SB.Perm) : (addC k n p).id = p.id := rfl

/-- erase up to n copies of k -/
def eraseN (k : Nat) : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => eraseN k n (l.erase k)

/-- 122.1/122.1b (R18): up to n counters of kind k removed; a keyword counter kind loses its keyword
(kwc bit cleared) only when the last counter of that kind is removed (kwc recomputed from the count) -/
def remC (k n : Nat) (p : SB.Perm) : SB.Perm :=
  { p with ctrs := eraseN k n p.ctrs,
           kwc := if SB.CK.kwBase ≤ k && 0 < p.ctrs.count k && (eraseN k n p.ctrs).count k == 0
                    && p.kwc.testBit (k - SB.CK.kwBase) then p.kwc ^^^ 2 ^ (k - SB.CK.kwBase) else p.kwc }

@[simp] theorem remC_id (k n : Nat) (p : SB.Perm) : (remC k n p).id = p.id := rfl

/-- how many counters of kind k the battlefield permanent t has (0 if none) -/
def ctrsAt (g : Game) (t k : Nat) : Nat :=
  ((g.objs.find? fun o => o.p.id == t && o.zone == .battlefield).map (fun o => o.p.ctrs.count k)).getD 0

def setLife (g : Game) (pl : Nat) (d : Int) : Game :=
  { g with pls := g.pls.modify pl fun p => { p with life := p.life + d } }

/-- 800.4a (R83, GAPS 358): player pl is seated and has not left the game; player effects need it -/
def liveP (g : Game) (pl : Nat) : Bool := (g.pls[pl]?).any (!·.lost)

/-- 903.3/903.10a (R108): the commander key of the object src as it deals damage: its commander
designation, unless it is a token or a copy (a copy of a commander is not a commander) -/
def cmdKey (g : Game) (src : Nat) : Option Nat :=
  match g.objs.find? (·.p.id == src) with
  | some o => if o.token || o.copy then none else o.cmdr
  | none => none

/-- 903.10a (R108): add n to the running total for commander key k -/
def addCdm (k n : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, n)]
  | (k', m) :: r => if k' = k then (k', m + n) :: r else (k', m) :: addCdm k n r


/-- 903.10a (R108): record combat damage n dealt to player pl by src if src is a commander;
otherwise (noncombat damage, or no commander) the player records are unchanged -/
def cdmPls (g : Game) (src pl n : Nat) (cmb : Bool) (ps : List SB.Pl) : List SB.Pl :=
  match (if cmb then cmdKey g src else none) with
  | none => ps
  | some k => ps.modify pl fun p => { p with cdm := addCdm k n p.cdm }

def cdmRec (g : Game) (src pl n : Nat) (cmb : Bool) (h : Game) : Game := { h with pls := cdmPls g src pl n cmb h.pls }

@[simp] theorem cdmRec_eq (g : Game) (src pl n : Nat) (cmb : Bool) (h : Game) :
    cdmRec g src pl n cmb h = { h with pls := cdmPls g src pl n cmb h.pls } := rfl

/-- R111: the commander-damage record leaves every life total and poison count alone -/
theorem cdmPls_life (g : Game) (src pl n : Nat) (cmb : Bool) (ps : List SB.Pl) (q : Nat) :
    ((cdmPls g src pl n cmb ps)[q]?).map (·.life) = (ps[q]?).map (·.life) := by
  unfold cdmPls; split
  · rfl
  · simp only [List.getElem?_modify]; split <;> cases ps[q]? <;> simp

theorem cdmPls_poison (g : Game) (src pl n : Nat) (cmb : Bool) (ps : List SB.Pl) (q : Nat) :
    ((cdmPls g src pl n cmb ps)[q]?).map (·.poison) = (ps[q]?).map (·.poison) := by
  unfold cdmPls; split
  · rfl
  · simp only [List.getElem?_modify]; split <;> cases ps[q]? <;> simp

/-- 903.10a (R108): the record only touches the commander-damage tally -/
theorem cdmPls_spec (g : Game) (src pl n : Nat) (cmb : Bool) (ps : List SB.Pl) :
    ∃ f : SB.Pl → SB.Pl, (∀ p, f p = { p with cdm := (f p).cdm }) ∧ cdmPls g src pl n cmb ps = ps.modify pl f := by
  unfold cdmPls; split
  · exact ⟨id, fun _ => rfl, by simp⟩
  · exact ⟨_, fun _ => rfl, rfl⟩

@[simp] theorem cdmPls_length (g : Game) (src pl n : Nat) (cmb : Bool) (ps : List SB.Pl) :
    (cdmPls g src pl n cmb ps).length = ps.length := by
  unfold cdmPls; split <;> simp

theorem cdmPls_get (g : Game) (src pl n : Nat) (cmb : Bool) (ps : List SB.Pl) (i : Nat) :
    (cdmPls g src pl n cmb ps)[i]?.map (fun p => (p.life, p.poison, p.drewEmpty, p.lost, p.prot, p.hexq, p.shroud)) =
      ps[i]?.map (fun p => (p.life, p.poison, p.drewEmpty, p.lost, p.prot, p.hexq, p.shroud)) := by
  unfold cdmPls; split
  · rfl
  · simp only [List.getElem?_modify]; by_cases h : pl = i <;> simp [h] <;> cases ps[i]? <;> rfl

private def stampCounterKey (g : Game) (key : List Int) : Game :=
  { g with
    fresh := g.fresh + 1
    ext := fun tag => if tag = counterStampTag then
      (key ++ [Int.ofNat g.fresh]) :: (g.ext tag).filter (fun row => row.take 2 != key)
      else g.ext tag }

/-- Counters of one kind on one permanent share the timestamp of the latest placement. -/
def stampCounterKind (g : Game) (id kind : Nat) : Game :=
  stampCounterKey g (counterStampKey id kind)

/-- Counter families represented by dedicated fields have keys outside the named kind codes. -/
inductive SpecialCounterKind
  | plus | minus | loyalty | poison | lore | defense | capped

def SpecialCounterKind.key : SpecialCounterKind → Int
  | .plus => -1
  | .minus => -2
  | .loyalty => -3
  | .poison => -4
  | .lore => -5
  | .defense => -6
  | .capped => -7

def stampSpecialCounter (g : Game) (id : Nat) (kind : SpecialCounterKind) : Game :=
  stampCounterKey g [Int.ofNat id, kind.key]

def counterPlacementEventTag : Nat := 136

/-- The count immediately before and after one counter placement. Dedicated
counter fields use the same negative kind codes as their timestamp records. -/
def counterPlacementEvent (object : Nat) (kind : Int) (before amount : Nat) : Event :=
  .ext counterPlacementEventTag [object, kind, before, before + amount]

def specialCountersAt (g : Game) (id : Nat) (kind : SpecialCounterKind) : Nat :=
  if kind.key == SpecialCounterKind.poison.key then ((g.pls[id]?).map (·.poison)).getD 0
  else ((g.objs.find? fun o => o.p.id == id && o.zone == .battlefield).map fun o => match kind with
    | .plus => o.p.plus
    | .minus => o.p.minus
    | .loyalty => o.p.loyalty
    | .lore => o.p.lore
    | .defense => o.p.defense
    | .capped => o.p.capped
    | .poison => 0).getD 0

def specialCounterPlacement (g : Game) (id : Nat) (kind : SpecialCounterKind) (amount : Nat) : Event :=
  counterPlacementEvent id kind.key (specialCountersAt g id kind) amount

def namedCounterPlacement (g : Game) (id kind amount : Nat) : Event :=
  counterPlacementEvent id kind (ctrsAt g id kind) amount

/-- A named counter removal records the kind and the counts on
both sides of the event. Its decreasing count cannot match a placement. -/
def namedCounterRemoval (g : Game) (id kind amount : Nat) : Event :=
  let before := ctrsAt g id kind
  .ext counterPlacementEventTag [id, kind, before, Int.ofNat (before - amount)]

/-- Keep the exact before and after counts of the counter losses
caused by one damage event, even when damage events are batched. -/
def damageCounterLosses (g : Game) (target amount : Nat) : List Event :=
  match g.objs.find? (fun o => o.p.id == target && onBf o) with
  | none => []
  | some o =>
    let p := o.p
    let remove (kind : SpecialCounterKind) (before : Nat) : List Event :=
      if amount == 0 || before == 0 then []
      else [.ext counterPlacementEventTag [target, kind.key, before, Int.ofNat (before - amount)]]
    (if p.pw then remove .loyalty p.loyalty else []) ++
      (if p.siege || p.battleNS then remove .defense p.defense else [])

def damageObjectEvents (g : Game) (source target amount : Nat) : List Event :=
  .dmgObj source target amount :: damageCounterLosses g target amount

theorem battle_defense_removed_by_damage (g : Game) (target amount : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == target && onBf x) = some o)
    (battle : (o.p.siege || o.p.battleNS) = true) (positive : amount ≠ 0) (defended : o.p.defense ≠ 0) :
    .ext counterPlacementEventTag
        [target, SpecialCounterKind.defense.key, o.p.defense, Int.ofNat (o.p.defense - amount)] ∈
      damageCounterLosses g target amount := by
  simp [found, battle, positive, defended, damageCounterLosses, List.mem_append]

/-- The nonempty counter families a permanent receives as it enters. -/
def entryCounterKinds (p : SB.Perm) : List Int :=
  p.ctrs.eraseDups.map Int.ofNat ++
    ([(p.plus, SpecialCounterKind.plus), (p.minus, .minus), (p.loyalty, .loyalty),
      (p.lore, .lore), (p.defense, .defense), (p.capped, .capped)].filter (fun entry => entry.1 != 0)).map
      (fun entry => entry.2.key)

/-- Entry counters arrive with the permanent, so they use the timestamp of the entry. -/
def entryCounterExt (p : SB.Perm) (ext : Nat → List (List Int)) (tag : Nat) : List (List Int) :=
  if tag = counterStampTag then
    let keys := entryCounterKinds p
    if keys.isEmpty then ext tag else
      keys.map (fun key => [Int.ofNat p.id, key, Int.ofNat p.ts]) ++
        (ext tag).filter (fun row => row.head? != some (Int.ofNat p.id))
  else ext tag

@[simp] theorem entryCounterExt_other (p : SB.Perm) (ext : Nat → List (List Int)) (tag : Nat)
    (different : tag ≠ counterStampTag) : entryCounterExt p ext tag = ext tag := by
  simp [entryCounterExt, different]

theorem entryCounterExt_record (p : SB.Perm) (ext : Nat → List (List Int)) (key : Int)
    (present : key ∈ entryCounterKinds p) :
    [Int.ofNat p.id, key, Int.ofNat p.ts] ∈ entryCounterExt p ext counterStampTag := by
  have nonempty : (entryCounterKinds p).isEmpty = false := by
    cases h : entryCounterKinds p <;> simp_all
  simp only [entryCounterExt, if_true, nonempty, Bool.false_eq_true, if_false]
  exact List.mem_append_left _ (List.mem_map_of_mem present)

/-- 702.155a: record the entry turn for later chapter triggers. Discard
older turn records when another permanent enters. -/
def battlefieldEntryTag : Nat := 126

def entryCounterPlacerTag : Nat := 156
def entryCounterChoiceTag : Nat := 157

/-- An entry counter uses the effector's choice for this kind when one
was supplied, and the entering permanent's controller otherwise. -/
def entryCounterPlacer (p : SB.Perm) (ext : Nat → List (List Int)) (kind : Int) : Nat :=
  ((ext entryCounterChoiceTag).find? (fun row => row.take 2 == [(p.id : Int), kind]) >>= fun row =>
    (row[2]?).map Int.toNat).getD p.ctrl

def recordedEntryCounterPlacer (g : Game) (id : Nat) (kind : Int) : Option Nat :=
  (g.ext entryCounterPlacerTag).find? (fun row => row.take 2 == [(id : Int), kind]) >>= fun row =>
    (row[2]?).map Int.toNat

def battlefieldEntryExt (p : SB.Perm) (turn : Nat) (ext : Nat → List (List Int))
    (tag : Nat) : List (List Int) :=
  if tag = battlefieldEntryTag then
    [(p.id : Int), (turn : Int)] :: (ext tag).filter (fun row => row[1]? == some (turn : Int))
  else if tag = entryCounterPlacerTag then
    (entryCounterKinds p).map (fun kind => [(p.id : Int), kind, (entryCounterPlacer p ext kind : Int)]) ++
      (ext tag).filter (fun row => row.head? != some (p.id : Int))
  else entryCounterExt p ext tag

theorem battlefieldEntryExt_placer (p : SB.Perm) (turn : Nat) (ext : Nat → List (List Int))
    (kind : Int) (present : kind ∈ entryCounterKinds p) :
    [(p.id : Int), kind, (entryCounterPlacer p ext kind : Int)] ∈ battlefieldEntryExt p turn ext entryCounterPlacerTag := by
  simp only [battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, Nat.reduceEqDiff,
    if_false, if_true]
  exact List.mem_append_left _ (List.mem_map_of_mem present)

@[simp] theorem battlefieldEntryExt_counters (p : SB.Perm) (turn : Nat) (ext : Nat → List (List Int)) :
    battlefieldEntryExt p turn ext counterStampTag = entryCounterExt p ext counterStampTag := by
  simp [battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, counterStampTag]

@[simp] theorem battlefieldEntryExt_other (p : SB.Perm) (turn : Nat) (ext : Nat → List (List Int))
    (tag : Nat) (entry : tag ≠ battlefieldEntryTag) (counter : tag ≠ counterStampTag)
    (placer : tag ≠ entryCounterPlacerTag) :
    battlefieldEntryExt p turn ext tag = ext tag := by
  simp [battlefieldEntryExt, entry, counter, placer]

@[simp] theorem stampSpecialCounter_objs (g : Game) (id : Nat) (kind : SpecialCounterKind) :
    (stampSpecialCounter g id kind).objs = g.objs := rfl

@[simp] theorem stampSpecialCounter_pls (g : Game) (id : Nat) (kind : SpecialCounterKind) :
    (stampSpecialCounter g id kind).pls = g.pls := rfl

@[simp] theorem stampSpecialCounter_evs (g : Game) (id : Nat) (kind : SpecialCounterKind) :
    (stampSpecialCounter g id kind).evs = g.evs := rfl

@[simp] theorem stampCounterKind_objs (g : Game) (id kind : Nat) :
    (stampCounterKind g id kind).objs = g.objs := rfl

@[simp] theorem stampCounterKind_pls (g : Game) (id kind : Nat) :
    (stampCounterKind g id kind).pls = g.pls := rfl

@[simp] theorem stampCounterKind_evs (g : Game) (id kind : Nat) :
    (stampCounterKind g id kind).evs = g.evs := rfl

theorem stampCounterKind_ext_other (g : Game) (id kind tag : Nat) (h : tag ≠ counterStampTag) :
    (stampCounterKind g id kind).ext tag = g.ext tag := by
  simp [stampCounterKind, stampCounterKey, h]

theorem stampSpecialCounter_ext_other (g : Game) (id tag : Nat) (kind : SpecialCounterKind)
    (h : tag ≠ counterStampTag) :
    (stampSpecialCounter g id kind).ext tag = g.ext tag := by
  simp [stampSpecialCounter, stampCounterKey, h]

/-- A placement stamps all counters in that field with one shared clock value. -/
theorem stampSpecialCounter_record (g : Game) (id : Nat) (kind : SpecialCounterKind) :
    (stampSpecialCounter g id kind).fresh = g.fresh + 1 ∧
      (stampSpecialCounter g id kind).ext counterStampTag =
        [Int.ofNat id, kind.key, Int.ofNat g.fresh] ::
          (g.ext counterStampTag).filter (fun row => row.take 2 != [Int.ofNat id, kind.key]) := by
  simp [stampSpecialCounter, stampCounterKey]

def counterKindStamp (g : Game) (id kind : Nat) : Option Nat :=
  if ctrsAt g id kind = 0 then none else recordedCounterStamp g id kind

def prim (src : Nat) (g : Game) : Prim → Game
  | .dmg t n => if n = 0 ∨ !dmgAt g t then g else   -- 120.1a (R34)
      { onObj g t (fun o => { o with p := hit n o.p }) with   -- 122.1c: a shield counter prevents it (no damage event)
        evs := if shieldedAt g t then g.evs else g.evs ++ damageObjectEvents g src t n }
  | .dmgPl pl n cmb => if n = 0 ∨ !liveP g pl then g else { cdmRec g src pl n cmb (setLife g pl (-(n : Int))) with evs := g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] }
  | .plus t n => if n = 0 ∨ !present g t then g else
      stampSpecialCounter
        { onObj g t (fun o => { o with p := { o.p with plus := o.p.plus + n } }) with
          evs := g.evs ++ [.ctr t n, specialCounterPlacement g t .plus n] } t .plus
  | .minus t n => if n = 0 ∨ !present g t then g else
      stampSpecialCounter
        { onObj g t (fun o => { o with p := { o.p with minus := o.p.minus + n } }) with
          evs := g.evs ++ [.ctr t (-(n : Int)), specialCounterPlacement g t .minus n] } t .minus
  | .life pl d => if d = 0 ∨ !liveP g pl then g else { setLife g pl d with evs := g.evs ++ [.lifeChg pl d] }
  | .poison pl n => if n = 0 ∨ !liveP g pl then g else
      stampSpecialCounter { g with pls := g.pls.modify pl fun p => { p with poison := p.poison + n } } pl .poison
  | .ctr t k n => if n = 0 ∨ !present g t then g else
      stampCounterKind { onObj g t (fun o => { o with p := addC k n o.p }) with
        evs := g.evs ++ [.ctr t n, namedCounterPlacement g t k n] } t k
  | .unctr t k n => if n = 0 ∨ ctrsAt g t k = 0 then g else
      { onObj g t (fun o => { o with p := remC k n o.p }) with evs := g.evs ++ [.ctr t (-((min n (ctrsAt g t k) : Nat) : Int)), namedCounterRemoval g t k n] }
  | .heal t n => if n = 0 ∨ !present g t then g else onObj g t (fun o => { o with p := { o.p with damage := o.p.damage - n } })
  | .loy t n => if n = 0 ∨ !present g t then g else
      stampSpecialCounter
        { onObj g t (fun o => { o with p := { o.p with loyalty := o.p.loyalty + n } }) with
          evs := g.evs ++ [.ctr t n, specialCounterPlacement g t .loyalty n] } t .loyalty

/-- 608.2c: in order. -/
def runPrims (src : Nat) (g : Game) (ps : List Prim) : Game := ps.foldl (prim src) g

/-! ## Theorems (all states) -/

/-- 608.2b/101.3: an instruction on an object that is gone changes nothing. -/
theorem gone_noop (src : Nat) (g : Game) (t n : Nat) (h : present g t = false) :
    prim src g (.dmg t n) = g ∧ prim src g (.plus t n) = g ∧ prim src g (.minus t n) = g := by
  simp [prim, h, dmgAt_of_gone h]

/-- A successful placement gives every counter of that kind the same new stamp. -/
theorem prim_counter_stamp (src : Nat) (g : Game) (t k n : Nat) (hn : n ≠ 0)
    (hp : present g t = true) :
    let placed := prim src g (.ctr t k n)
    placed.fresh = g.fresh + 1 ∧
      placed.ext counterStampTag =
        (counterStampKey t k ++ [Int.ofNat g.fresh]) ::
          (g.ext counterStampTag).filter (fun row => row.take 2 != counterStampKey t k) ∧
      (ctrsAt placed t k ≠ 0 → counterKindStamp placed t k = some g.fresh) := by
  dsimp only
  have executed : prim src g (.ctr t k n) =
      stampCounterKind { onObj g t (fun o => { o with p := addC k n o.p }) with
        evs := g.evs ++ [.ctr t n, namedCounterPlacement g t k n] } t k := by simp [prim, hn, hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [executed]; rfl
  · rw [executed]; simp [stampCounterKind, stampCounterKey, onObj]
  · intro live
    unfold counterKindStamp
    rw [if_neg live, executed]
    simp [recordedCounterStamp, stampCounterKind, stampCounterKey, onObj, counterStampKey]

/-- 120.8 / 119.9: zero amounts are not events and change nothing. -/
theorem zero_noop (src : Nat) (g : Game) (t pl : Nat) :
    prim src g (.dmg t 0) = g ∧ prim src g (.dmgPl pl 0) = g ∧ prim src g (.life pl 0) = g := by
  simp [prim]

/-- R83 (GAPS 358): for a seated player still in the game the player primitives are the old ones -/
theorem dmgPl_seated (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) (h : liveP g pl = true) :
    prim src g (.dmgPl pl n cmb) = if n = 0 then g else { cdmRec g src pl n cmb (setLife g pl (-(n : Int))) with evs := g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] } := by
  simp [prim, h]

theorem life_seated (src : Nat) (g : Game) (pl : Nat) (d : Int) (h : liveP g pl = true) :
    prim src g (.life pl d) = if d = 0 then g else { setLife g pl d with evs := g.evs ++ [.lifeChg pl d] } := by
  simp [prim, h]

@[simp] theorem modify_poison_zero (ps : List SB.Pl) (pl : Nat) :
    (ps.modify pl fun p => { p with poison := p.poison + 0 }) = ps := by
  have unchanged : (fun p : SB.Pl => { p with poison := p.poison + 0 }) = id := by
    funext p
    cases p
    simp
  rw [unchanged, List.modify_id]

theorem poison_seated (src : Nat) (g : Game) (pl n : Nat) (h : liveP g pl = true) :
    prim src g (.poison pl n) = if n = 0 then g else
      stampSpecialCounter { g with pls := g.pls.modify pl fun p => { p with poison := p.poison + n } } pl .poison := by
  simp [prim, h]

/-- 800.4a: an unseated or departed player: no change, no event -/
theorem player_dead (src : Nat) (g : Game) (pl n : Nat) (d : Int) (cmb : Bool) (h : liveP g pl = false) :
    prim src g (.dmgPl pl n cmb) = g ∧ prim src g (.life pl d) = g ∧ prim src g (.poison pl n) = g := by
  simp [prim, h]

theorem onObj_ids (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) :
    (onObj g i f).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold onObj; rw [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split
  · rw [(hf o).1, (hf o).2]
  · rfl

/-- effects never create, destroy or move objects (only SBAs/moves do): ids and zones kept. -/
theorem prim_keeps_ids (src : Nat) (g : Game) (q : Prim) :
    (prim src g q).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    g.fresh ≤ (prim src g q).fresh := by
  cases q <;> simp only [prim] <;> (try split) <;> (try exact ⟨rfl, Nat.le_refl _⟩) <;>
    first
    | exact ⟨onObj_ids _ _ _ (fun _ => ⟨rfl, rfl⟩), Nat.le_refl _⟩
    | exact ⟨onObj_ids _ _ _ (fun o => ⟨hit_id _ o.p, rfl⟩), Nat.le_refl _⟩
    | exact ⟨rfl, Nat.le_refl _⟩
    | exact ⟨onObj_ids _ _ _ (fun _ => ⟨rfl, rfl⟩), Nat.le_succ _⟩
    | exact ⟨rfl, Nat.le_succ _⟩

theorem runPrims_keeps_ids (src : Nat) (ps : List Prim) : ∀ g : Game,
    (runPrims src g ps).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    g.fresh ≤ (runPrims src g ps).fresh := by
  induction ps with
  | nil => intro g; exact ⟨rfl, Nat.le_refl _⟩
  | cons q qs ih =>
    intro g; simp only [runPrims, List.foldl_cons]
    have h1 := prim_keeps_ids src g q
    have h2 := ih (prim src g q)
    exact ⟨h2.1.trans h1.1, Nat.le_trans h1.2 h2.2⟩


/-- 122.1c: damage to a permanent with a shield counter: prevented (no damage marked, no loyalty/defense
lost) and one shield counter removed -/
theorem hit_shielded (n : Nat) (p : SB.Perm) (h : shielded p = true) :
    hit n p = { p with ctrs := p.ctrs.erase SB.CK.shield } ∧ (hit n p).damage = p.damage := by
  constructor <;> simp [hit, h]

/-- without a shield counter damage is dealt exactly as before (120.3) -/
theorem hit_unshielded (n : Nat) (p : SB.Perm) (h : shielded p = false) : hit n p = hurt n p := by
  simp [hit, h]

/-- 122.1c on the game: damage to a shielded permanent is no damage event (it was prevented, 615) -/
theorem dmg_shielded_noevent (src : Nat) (g : Game) (t n : Nat) (h : shieldedAt g t = true) :
    (prim src g (.dmg t n)).evs = g.evs := by
  simp only [prim]; split
  · rfl
  · simp [h]

/-- with no shield counter on t, the damage primitive is exactly the old one (hurt + dmgObj event) -/
theorem dmg_unshielded (src : Nat) (g : Game) (t n : Nat) (hn : n ≠ 0) (hp : dmgAt g t = true)
    (h : ∀ o ∈ g.objs, o.p.id = t → o.zone = .battlefield → shielded o.p = false) :
    prim src g (.dmg t n) = { onObj g t (fun o => { o with p := hurt n o.p }) with evs := g.evs ++ damageObjectEvents g src t n } := by
  have hs : shieldedAt g t = false := by
    unfold shieldedAt; rw [List.any_eq_false]; intro o ho; have := h o ho
    by_cases h1 : o.p.id = t <;> by_cases h2 : o.zone = .battlefield <;> simp_all
  have e : onObj g t (fun o => { o with p := hit n o.p }) = onObj g t (fun o => { o with p := hurt n o.p }) := by
    unfold onObj; congr 1; apply List.map_congr_left; intro o ho
    split
    · rename_i hc; simp at hc; show ({ o with p := hit n o.p } : GO) = { o with p := hurt n o.p }; rw [hit_unshielded _ _ (h o ho hc.1 hc.2)]
    · rfl
  simp [prim, hn, hp, hs, e]

example :
    let battle : SB.Perm :=
      { id := 1, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 1,
        creatureOrBattle := true, ctype := 2 ^ SB.CT.battle, battleNS := true, defense := 4 }
    let g : Game := { objs := [{ zone := .battlefield, p := battle }], pls := [], fresh := 2 }
    let result := prim 0 g (.dmg 1 3)
    (objById result 1).map (fun o => (o.p.defense, o.p.damage)) = some (1, 0) := by decide

example :
    let battleCreature : SB.Perm :=
      { id := 1, ctrl := 0, tough := 5, damage := 0, dt := false, legend := false, name := 1,
        creatureOrBattle := true, ctype := 2 ^ SB.CT.battle + 2 ^ SB.CT.creature,
        siege := true, defense := 5 }
    ((hurt 2 battleCreature).defense, (hurt 2 battleCreature).damage) = (3, 2) := by decide

end CR.Gm

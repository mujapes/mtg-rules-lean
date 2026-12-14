import CR.LayerType
import CR.PTStatic

/-!
# Rule 613 example: Humility and Opalescence

The example uses the loop's layer-4 rows, layer-6 ability readers, timestamp
ordering and SBA window. Each multi-layer effect hands its affected IDs from
its first layer to its layer-7b part. The example builds those records for
each supplied board. The general card compiler still needs to generate and
carry these records automatically.
-/
namespace CR.LayerInteractions
open CR CR.Gm CR.SB

/-- A layer-7b continuation after an earlier layer selected its targets. -/
structure LockedSet where
  affected : List Nat
  timestamp : Nat
  value : Nat → Int × Int

def lockedPT (base : Nat → Int × Int) (rows : List LockedSet) (_ : Game) (o : GO) : Nat × Int :=
  let active := rows.filter fun row => row.affected.contains o.p.id
  let ordered := active.map fun row => (⟨.ptSet, row.timestamp, 0, 0, fun _ => row.value o.p.id⟩ : CEff (Int × Int))
  let (power, toughness) := chars (base o.p.id) ordered
  let counters : Int := (o.p.plus : Int) - o.p.minus
  ((power + counters).toNat, toughness + counters)

theorem lockedPT_idem (base : Nat → Int × Int) (rows : List LockedSet) (g : Game) :
    setPT (lockedPT base rows) (setPT (lockedPT base rows) g) = setPT (lockedPT base rows) g :=
  PTStatic.setPT_idem_of_dep _ (fun _ _ _ => rfl) g

/-- Updating a source's ability record cannot disable a previously selected
layer-7b continuation. The selector has already run and is outside this reader. -/
theorem lockedPT_source_independent (base : Nat → Int × Int) (rows : List LockedSet)
    (before after : Game) (o : GO) :
    lockedPT base rows after o = lockedPT base rows before o := rfl

/-! The supplied board contains two enchantments, one creature, and an Aura.
The Aura is excluded by Opalescence even though it is an enchantment. -/
private def humilityName : Nat := 1
private def opalescenceName : Nat := 2
private def witnessCreature : Nat := 3
private def witnessAura : Nat := 4

private def card (id timestamp types : Nat) (creature aura : Bool) : GO :=
  { zone := .battlefield
    p := { id := id, name := id, ctrl := 0, ts := timestamp, tough := 2, damage := 0, dt := false,
           legend := false, power := 2, ctype := types, aura := aura, tyP := some (types, creature, []) } }

private def fixture (humilityTime opalescenceTime : Nat) (second : Option Nat := none) : Game :=
  let extra := (second.map fun timestamp =>
    { card 5 timestamp (2 ^ CT.enchantment) false false with p.name := opalescenceName }).toList
  { objs := [card humilityName humilityTime (2 ^ CT.enchantment) false false,
             card opalescenceName opalescenceTime (2 ^ CT.enchantment) false false,
             card witnessCreature 0 (2 ^ CT.creature) true false,
             { card witnessAura 0 (2 ^ CT.enchantment) false true with
               p.attached := some witnessCreature, p.attachOK := true }] ++ extra,
    fresh := 6,
    pls := [{ life := 20, poison := 0, drewEmpty := false, lost := false }] }

private def opalescenceTargets (g : Game) (source : GO) : List GO :=
  g.objs.filter (fun o => onBf o && o.p.id != source.p.id && o.p.hasType CT.enchantment && !o.p.aura)

private def typeRows (source : GO) (targets : List GO) : List (List Int) :=
  targets.map (fun o => [(source.p.id : Int), 4, 1, Int.ofNat (2 ^ CT.creature), (source.p.ts : Int),
    -1, 0, 1, (o.p.id : Int), 0])

private def abilityRows (timestamp : Nat) (targets : List GO) : List (List Int) :=
  targets.flatMap (fun o =>
    [[(o.p.id : Int), 13, 1, 0, (timestamp : Int), -1, 0],
     [(o.p.id : Int), 6, 0, 0, (timestamp : Int), -1]])

private def addRows (g : Game) (rows : List (List Int)) : Game :=
  { g with ext := fun tag => if tag = lsTag then g.ext tag ++ rows else g.ext tag }

private def printedPT (_ : Nat) : Int × Int := (2, 2)
private def manaValue (g : Game) (id : Nat) : Int :=
  if (objById g id).any (fun o => o.p.name == humilityName || o.p.name == opalescenceName) then 4 else 1
private def printedAbilities (name : Nat) : List Nat := [name]

private def interaction (initial : Game) : WG :=
  let sources := initial.objs.filter (fun o => onBf o && !downNow initial o.p.id)
  let opalescences := sources.filter (fun o => o.p.name == opalescenceName)
  let humilities := sources.filter (fun o => o.p.name == humilityName)
  let animated := opalescences.map (fun source => (source, opalescenceTargets initial source))
  let typedInput := addRows initial (animated.flatMap (fun (source, targets) => typeRows source targets))
  let beforeAbilities := setTY anyT (tyG initial.tbase) typedInput
  let humbled := beforeAbilities.objs.filter (fun o => onBf o && o.p.isCreature)
  let board := addRows typedInput (humilities.flatMap (fun source => abilityRows source.p.ts humbled))
  let setters : List LockedSet :=
    (animated.map fun (source, targets) =>
      ⟨targets.map (·.p.id), source.p.ts, fun id => (manaValue initial id, manaValue initial id)⟩) ++
    (humilities.map fun source => ⟨humbled.map (·.p.id), source.p.ts, fun _ => (1, 1)⟩)
  { g := board, ty := tyG board.tbase, tyS := tyG_stable anyT board.tbase (lockedPT printedPT setters),
    pt := lockedPT printedPT setters, ptIdem := lockedPT_idem printedPT setters }

private def result (initial : Game) : Game :=
  (window (wsys (fun _ => [])) 1 0 (interaction initial)).g

private def observed (g : Game) : List (Nat × Bool × Nat × Int × List Nat) :=
  g.objs.map (fun o => (o.p.id, o.p.isCreature, o.p.power, o.p.tough, abNow printedAbilities g o.p))

theorem opalescence_newer :
    observed (result (fixture 1 2)) =
      [(1, true, 4, 4, []), (2, false, 2, 2, [2]), (3, true, 1, 1, []), (4, false, 2, 2, [4])] := by
  unfold result window
  rw [sbaFix_idle _ _ (by cbv)]
  cbv

theorem humility_newer :
    observed (result (fixture 2 1)) =
      [(1, true, 1, 1, []), (2, false, 2, 2, [2]), (3, true, 1, 1, []), (4, false, 2, 2, [4])] := by
  unfold result window
  rw [sbaFix_idle _ _ (by cbv)]
  cbv

/- Both animation effects continue to set P/T after their sources lose
their abilities. The newer Opalescence animates the older one. -/
#guard observed (result (fixture 2 1 (some 3))) ==
  [(1, true, 4, 4, []), (2, true, 4, 4, []), (3, true, 1, 1, []),
   (4, false, 2, 2, [4]), (5, true, 1, 1, [])]

/-! Rule 613.8: Blood Moon's effect changes whether Urborg's static
ability exists in layer 4. Urborg's earlier timestamp cannot make it
apply first. The basic Forest provides a visible test of which effect ran. -/

private def moonBoard (moonPresent : Bool) : Game :=
  let land := 2 ^ CT.land
  let urborg := card 1 1 land false false
  let forest := { card 2 0 land false false with p.tyP := some (land, false, [9024]) }
  let moon := card 3 2 (2 ^ CT.enchantment) false false
  let objects := [urborg, forest] ++ (if moonPresent then [moon] else [])
  let urborgRow : List Int := [1, 4, 1, 0, 1, -1, 0, 0, -1, Int.ofNat land, 9022]
  let moonRow : List Int := [3, 4, 2, 0, 2, -1, 0, 0, 1, 0, 9023, -1, 9020, 9021, 9022, 9023, 9024]
  addRows { objs := objects, pls := [], fresh := 4 } [urborgRow, moonRow]

private def moonObserved (moonPresent : Bool) : List (Nat × List Nat × List Nat) :=
  let g := moonBoard moonPresent
  g.objs.map fun o => (o.p.id, (tyG g.tbase g o).subs, abNow printedAbilities g o.p)

theorem moon_removes_earlier_urborg_effect :
    moonObserved true = [(1, [9023], []), (2, [9024], [2]), (3, [], [3])] := by
  cbv

theorem without_moon_urborg_makes_lands_swamps :
    moonObserved false = [(1, [9022], [1]), (2, [9024, 9022], [2])] := by
  cbv

end CR.LayerInteractions

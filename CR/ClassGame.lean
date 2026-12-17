import CR.ClassLevel
import CR.ObjectWords
import CR.FaceStep
import CR.GameStatic
/-!
# 717 Class level ON THE GAME (R17, GAPS 306: ClassLevel connected)

717.2b: "A level is a designation that any permanent can have. A Class retains its level even if it
stops being a Class. Levels are not a copiable characteristic." So the level lives in the
permanent's designation list `Perm.des` as `SB.Desig.classLevel n` (R17 hub edit), which gives for
free: not copiable (chars does not read des), cleared on a zone change (Perm.reborn,
400.7), and set by the loop's existing effect `EffI.desig`.

* `levelOf p`: the level; 717.2d none = 1
* `gainE t N`: the resolving level-N bar ("this Class's level becomes N", 717.2a) as a loop effect:
  read the level, drop that designation, add level N (EffI.look + EffI.desig)
* activation legality is ClassLevel.act on `levelOf` (level N-1, sorcery timing)
* 717.4/711.7: class levels and level counters (LevelCtr) are different things: the level reads
  only `des`, level counters live in `ctrs`
-/
namespace CR.ClassGame
open CR CR.Gm CR.GameValid

/-- the class levels a permanent is designated with (at most one when only gainE sets them) -/
abbrev lvls (p : SB.Perm) : List Nat := UNow.classLevels p

/-- 717.2d: a permanent with no level is treated as level 1 -/
def levelOf (p : SB.Perm) : Nat := (lvls p).head?.getD 1

/-- the level of object t in the game (1 if it is gone or has none) -/
def levelG (g : Game) (t : Nat) : Nat := ((g.objs.find? fun o => o.p.id == t && onBf o).map (levelOf ·.p)).getD 1

/-- 717.2a: "this Class's level becomes N" as a loop effect on the real Game -/
def gainE (t N : Nat) : EffI :=
  .look (fun g => levelG g t) fun l => .seq (.desig t (.classLevel l) false) (.desig t (.classLevel N) true)

/-- 717.2a: the level bar can be activated only at level N-1 with sorcery timing (ClassLevel.act on the game's level) -/
def canGain (sorc : Bool) (p : SB.Perm) (N : Nat) : Bool := (ClassLevel.act sorc (levelOf p) N).isSome

theorem levelOf_none (p : SB.Perm) (h : lvls p = []) : levelOf p = 1 := by simp [levelOf, h]

/-- the designation step itself: replacing level l by level N leaves level N -/
theorem desF_level (p : SB.Perm) (l N : Nat) (h : ∀ n, SB.Desig.classLevel n ∈ p.des → n = l) :
    levelOf (desF (.classLevel N) true (desF (.classLevel l) false p)) = N :=
by
  have h0 : ∀ d ∈ p.des.filter (· != SB.Desig.classLevel l),
      (match d with | .classLevel n => some n | _ => none) = (none : Option Nat) := by
    intro d hd
    rw [List.mem_filter] at hd
    cases d <;> first | rfl | (rename_i n; have := h n hd.1; subst this; simp at hd)
  have hn : (p.des.filter (· != SB.Desig.classLevel l)).filterMap
      (fun d => match d with | .classLevel n => some n | _ => none) = [] := List.filterMap_eq_nil_iff.mpr h0
  unfold levelOf lvls UNow.classLevels desF
  simp only [Bool.false_eq_true, ite_false, ite_true]
  split
  · rename_i hc
    exfalso
    simp at hc; exact hc.2 (h N hc.1)
  · simp [List.filterMap_cons, hn]

/-- 717.2b: the level is not a copiable characteristic -/
theorem level_not_copiable (p : SB.Perm) (d : SB.Desig) (on : Bool) :
    Gm.chars (desF d on p) = Gm.chars p :=
by
  unfold desF Gm.chars; split <;> (try split) <;> rfl

/-- 400.7: a permanent that changes zones is a new object with no level (level 1 again) -/
theorem reborn_level (p : SB.Perm) : levelOf p.reborn = 1 := by
  simp [levelOf, lvls, UNow.classLevels, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

/-- 717.2a: gaining a level is only possible from level N-1 (no skipping), with sorcery timing -/
theorem canGain_iff (sorc : Bool) (p : SB.Perm) (N : Nat) :
    canGain sorc p N = true ↔ sorc = true ∧ levelOf p + 1 = N := by
  unfold canGain ClassLevel.act; split <;> simp_all


/-- 717.4/711.7: level counters (702.87, Perm.ctrs kind CK.level) do not change a Class level -/
theorem level_ignores_counters (k n : Nat) (p : SB.Perm) : levelOf (addC k n p) = levelOf p := rfl

/-- Compile a class level bar into an ordinary sorcery-speed activated
ability and a gate that checks the current object's preceding level. -/
def levelBar (cost : Cost) : Ab := { mana := cost, sorc := true }

def levelBarSource (g : Game) (source : Nat) : Option Nat :=
  (findBf g source).map (fun o => (l1 g o.p).name)

def withLevelBar (R : Rules) (name level : Nat) (cost : Cost) : Rules :=
  let index := (R.ab name).length
  { R with
    ab := fun card => if card = name then R.ab card ++ [levelBar cost] else R.ab card
    actWhen := fun o k pos g =>
      if (l1 g o.p).name = name && k = index then canGain true o.p level
      else R.actWhen o k pos g
    eff := fun key =>
      if key.2 = 2 * index + 1 then
        .look (fun g => if levelBarSource g key.1 = some name then 1
          else if (g.lki.reverse.find? (·.id == key.1)).any (fun p => p.name == name) then 2 else 0)
          (fun kind => if kind = 1 then gainE key.1 level
            else if kind = 2 then .prims 0 [] else R.eff key)
      else R.eff key }

def classSubtype : Nat := 9017

/-- 303.6: a printed Class type line enables the Class card configuration.
The resulting bar uses its printed ability even after a type change. -/
def configureClassLevelBar (R : Rules) (printed : Nat → TyV) (name level : Nat)
    (cost : Cost) : Rules :=
  let line := printed name
  if line.ctype.testBit SB.CT.enchantment && line.subs.contains classSubtype then
    withLevelBar R name level cost
  else R

theorem class_configuration_requires_subtype (R : Rules) (printed : Nat → TyV)
    (name level : Nat) (cost : Cost) (missing : classSubtype ∉ (printed name).subs) :
    configureClassLevelBar R printed name level cost = R := by
  simp [configureClassLevelBar, missing]

/-- 717.2c: gaining a Class level starts by activating the registered
level bar at its own ability index and paying its mana cost. -/
theorem levelBar_activation (R : Rules) (name level : Nat) (cost : Cost) :
    ((withLevelBar R name level cost).ab name)[(R.ab name).length]? = some (levelBar cost) ∧
      (levelBar cost).mana = cost ∧ (levelBar cost).sorc = true := by
  refine ⟨?_, rfl, rfl⟩
  simp [withLevelBar]

/-- 717.3: the existing activated abilities retain their definitions,
timing gates and resolution effects when the new bar is registered.
The printed trigger table is unchanged at every index. -/
theorem levelBar_keeps_existing (R : Rules) (name level index : Nat) (cost : Cost)
    (o : GO) (g : Game) (pos : TurnPos) (old : index < (R.ab name).length) :
    ((withLevelBar R name level cost).ab name)[index]? = (R.ab name)[index]? ∧
      (withLevelBar R name level cost).actWhen o index pos g = R.actWhen o index pos g ∧
      (withLevelBar R name level cost).eff (o.p.id, 2 * index + 1) = R.eff (o.p.id, 2 * index + 1) ∧
      (withLevelBar R name level cost).abil = R.abil := by
  have different : index ≠ (R.ab name).length := Nat.ne_of_lt old
  have keyDifferent : 2 * index ≠ 2 * (R.ab name).length := by omega
  simp [withLevelBar, List.getElem?_append_left, old, different, keyDifferent]

theorem levelBar_gate (R : Rules) (name level : Nat) (cost : Cost) (o : GO)
    (pos : TurnPos) (g : Game) (hn : (l1 g o.p).name = name) :
    (withLevelBar R name level cost).actWhen o (R.ab name).length pos g = true ↔
      levelOf o.p + 1 = level := by
  simp [withLevelBar, hn, canGain_iff]

theorem levelBar_resolves (R : Rules) (name level : Nat) (cost : Cost) (source : Nat) (g : Game)
    (h : levelBarSource g source = some name) :
    ((withLevelBar R name level cost).eff (source, 2 * (R.ab name).length + 1)).run g =
      (gainE source level).run g := by
  simp [withLevelBar, EffI.run, h]

/-- A triggered ability listed on a level bar functions at that level
and every higher level. -/
def levelBarTrigger (level : Nat) (ability : GPat) : GPat :=
  fun source event => ClassLevel.has (levelOf source.p) level && ability source event

theorem levelBarTrigger_enabled (level : Nat) (ability : GPat) (source : GO) (event : Event) :
    levelBarTrigger level ability source event = true ↔
      level ≤ levelOf source.p ∧ ability source event = true := by
  simp [levelBarTrigger, ClassLevel.has]

/-- 717.2a: P/T static abilities associated with a level bar supply
effects only while their source is at that level or higher. -/
def levelBarStatic (level : Nat) (ability : Sab) : Sab :=
  fun g source => if ClassLevel.has (levelOf source.p) level then ability g source else []

theorem levelBarStatic_enabled (level : Nat) (ability : Sab) (g : Game) (source : GO)
    (reached : level ≤ levelOf source.p) :
    levelBarStatic level ability g source = ability g source := by
  simp [levelBarStatic, ClassLevel.has, reached]

theorem levelBarStatic_disabled (level : Nat) (ability : Sab) (g : Game) (source : GO)
    (lower : levelOf source.p < level) : levelBarStatic level ability g source = [] := by
  simp [levelBarStatic, ClassLevel.has, Nat.not_le.mpr lower]

/-- Register the printed ability instance supplied by a Class level.
The layer-six table reads the designation, independently of level counters. -/
def classLevelGrant (name level template index : Nat) : List Int :=
  [Int.ofNat name, Int.ofNat level, Int.ofNat template, Int.ofNat index, 0, 1]

theorem classLevelGrant_below (g : Game) (o : GO) (name level template index : Nat)
    (lower : levelOf o.p < level) :
    UNow.levelAbilityLine g o (classLevelGrant name level template index) = none := by
  have below : ¬ level ≤ (UNow.classLevels o.p).head?.getD 1 := Nat.not_le.mpr lower
  simp [UNow.levelAbilityLine, classLevelGrant, below]

#guard
  let p : SB.Perm :=
    { id := 2, ctrl := 0, name := 19, tough := 0, damage := 0, dt := false, legend := false }
  let card : GO := { p := p, zone := .battlefield }
  let g : Game := { objs := [card], pls := [], fresh := 3, ext := fun tag =>
    if tag == UNow.levelGrantTag then [classLevelGrant 19 2 20 0] else [] }
  let counterOnly := { p with ctrs := [SB.CK.level, SB.CK.level] }
  let reached := { p with des := [.classLevel 2] }
  let table := fun n => if n == 20 then [42] else []
  let abilities (p : SB.Perm) := abNow table { g with objs := [{ card with p }] } p
  let removed :=
    { g with
      objs := [{ card with p := reached }]
      ext := fun tag => if tag == lsTag then [[2, 13, 1, 0, 4, -1, 0]] else g.ext tag }
  (abilities p).isEmpty && (abilities counterOnly).isEmpty && abilities reached == [42] &&
    (abNow table removed reached).isEmpty

/-- 717.2a: an activated ability associated with a level bar must
also meet the ordinary activation restrictions. -/
def withLevelBarActivation (R : Rules) (name index level : Nat) : Rules :=
  { R with actWhen := fun o k pos g =>
    R.actWhen o k pos g &&
      ((l1 g o.p).name != name || k != index || ClassLevel.has (levelOf o.p) level) }

theorem levelBarActivation_enabled (R : Rules) (name index level : Nat)
    (o : GO) (pos : TurnPos) (g : Game) (named : (l1 g o.p).name = name) :
    (withLevelBarActivation R name index level).actWhen o index pos g = true ↔
      R.actWhen o index pos g = true ∧ level ≤ levelOf o.p := by
  simp [withLevelBarActivation, named, ClassLevel.has]

#guard
  let p : SB.Perm :=
    { id := 2, ctrl := 0, name := 19, tough := 0, damage := 0, dt := false, legend := false }
  let under : GO := { p := p, zone := .battlefield }
  let reached : GO := { under with p := { p with des := [.classLevel 2] } }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let game : Game := { objs := [under], pls := [player, player], fresh := 3 }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false,
      ab := fun name => if name == 19 then [{ mana := ⟨{}, 0, 0, {}⟩ }] else [], mab := fun _ => [], main := true }
  let gated := withLevelBarActivation rules 19 0 2
  let run (R : Rules) (g : Game) :=
    let start : CR.GameValidAll.FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g }, active := 0, holder := 0, passes := 0 }, pools := [{}, {}] } } }
    (CR.GameValidAll.fcstepF R (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false start (.m (.act 0 2 0 []))).cc.c.ps.s.stack
  let classLine := fun _ => ⟨2 ^ SB.CT.enchantment, false, [classSubtype]⟩
  let otherLine := fun _ => ⟨2 ^ SB.CT.enchantment, false, []⟩
  let barCost : Cost := ⟨{}, 0, 0, {}⟩
  let boost : Sab := levelBarStatic 2 (fun _ source =>
    [(source.p.id, .ptMod, fun pt => (pt.1 + 1, pt.2))])
  let table := fun name => if name == 19 then [boost] else []
  ((configureClassLevelBar rules classLine 19 2 barCost).ab 19).length == 2 &&
    ((configureClassLevelBar rules otherLine 19 2 barCost).ab 19).length == 1 &&
    (staticEffs table game).isEmpty &&
    !(staticEffs table { game with objs := [reached] }).isEmpty &&
    (run gated game).isEmpty &&
    run gated { game with objs := [reached] } == [(2, 1)] &&
    (run { gated with actWhen := fun _ _ _ _ => false } { game with objs := [reached] }).isEmpty

end CR.ClassGame

import CR.LayerType
import CR.LayerOrd
import CR.StickerTrace
import CR.CtrKinds
/-!
# Layer 7 (613.4a-d) as the last stages of the ONE layer pass (core item 1, 12-11/12 night)

The pass `UNow.uNow` applies layers 1-6 (ranks 1-6) to the per-object value `CV`. This module adds the P/T
stages 7a-7d (ranks 7-10) on the SAME map, extended by the P/T value: `PV = CV × (Int × Int)`.
`uAll` = layers 1-6 (`uNow`), then 7a-7d (`uPT`), each sublayer through the generic pass
`LayerPass.charPass` (613.3 CDA first, 613.7 timestamp order, 613.8 dependency on existence and affected
set). Since `charPass` filters by rank and every row here has rank 7-10, the stage is exactly the ranks
7-10 of one charPass continued from the layer-6 result.

THE P/T ROW LANGUAGE (`PRow`): sublayer, fixed target or selector read on the CURRENT map (the layer-1..6
results of this pass and the P/T of earlier 7x rows, 611.3c), timestamp, CDA flag, 613.7n `res`, existence
read on the current map (604.2/604.3), and the change of the P/T value, which may read the current map
through VALUE EXPRESSIONS (`PE`): constants (X records are constants written at resolution), counts of
objects matching a selector, the source's / another object's current P/T, sums and integer multiples.

Rows of the pass (`pRows`):
* Game.pteffs (613.4b set rows, list order = timestamp order);
* the P/T store rows (tag 41, `[obj, k, a, b, ts, end]`, `[obj, k, a, b, ts, end, src]`: k = 0 set 7b,
  1 modify 7c, other switch 7d; a sourced row exists while its source is on the battlefield IN THE PASS);
* plus-one / minus-one counters (613.4c, 7c, timestamp 0);
* static P/T abilities: card data `ptab : Nat → List PAb` (by card name, indexed like every ability table),
  instance (nm, k) of object j is a row that exists while j's CURRENT layer-6 value has that instance
  (`UNow.abOf`: printed abilities of its layer-1 name unless lost / removed, plus rank-13 grants) and j is on
  the battlefield (CDAs: every zone, 604.3).

The P/T reader `ptA` reads the pass on the game with stored P/T erased (as the previous engine did): the
written P/T records are layer 7's own output and never an input (idempotent: `ptA_idem`).
-/
namespace CR.UNowPT
open CR CR.Gm CR.UNow CR.LayerMap

/-- the layer-7 part of a value: its P/T and the 613.6 locks (instance keys of multi-sublayer abilities that
already chose this object) -/
structure PS where
  pt : Int × Int
  lk : List (Nat × Nat × Nat) := []

abbrev PV := CV × PS

/-- 208.3 and 107.2: a battlefield noncreature has no P/T to use in an expression.
The pass retains its rows so that they still apply if a later pass makes it a creature. -/
def readPT (v : PV) : Int × Int :=
  if v.1.bf && !v.1.ty.cre then (0, 0) else v.2.pt

/-- value expressions of P/T rows, read on the current map of the pass -/
inductive PE where
  | k : Int → PE
  /-- the number of objects (other than the source when the flag is set) whose current value satisfies the
  selector (source value, object value): "for each other creature you control" -/
  | cnt : (CV → CV → Bool) → Bool → PE
  | spw : PE
  | stg : PE
  | pwOf : Nat → PE
  | tgOf : Nat → PE
  | add : PE → PE → PE
  | mul : Int → PE → PE

def PE.ev (ids : List Nat) (m : M PV) (src : Nat) : PE → Int
  | .k n => n
  | .cnt s o => ((ids.filter fun i => (!o || i != src) && s (m src).1 (m i).1).length : Int)
  | .spw => (readPT (m src)).1
  | .stg => (readPT (m src)).2
  | .pwOf j => (readPT (m j)).1
  | .tgOf j => (readPT (m j)).2
  | .add a b => a.ev ids m src + b.ev ids m src
  | .mul n a => n * a.ev ids m src

/-- All four characteristic expressions see zero for a noncreature permanent, irrespective of
its printed numbers, its counters, or any earlier P/T rows in this pass. -/
theorem pe_noncreature (ids : List Nat) (m : M PV) (i src : Nat)
    (hb : (m i).1.bf = true) (hc : (m i).1.ty.cre = false) :
    (PE.spw.ev ids m i = 0) ∧ (PE.stg.ev ids m i = 0) ∧
      ((PE.pwOf i).ev ids m src = 0) ∧ ((PE.tgOf i).ev ids m src = 0) := by
  simp [PE.ev, readPT, hb, hc]

/-- Numeric reads of a creature preserve the signed P/T accrued so far in the pass. -/
theorem readPT_creature (v : PV) (hc : v.1.ty.cre = true) :
    readPT v = v.2.pt := by
  simp [readPT, hc]

/-- the P/T change: 7a/7b set to values, 7c modify by values, 7d switch -/
inductive POp where
  | set : PE → PE → POp
  | mod : PE → PE → POp
  | sw : POp

def POp.ap (ids : List Nat) (m : M PV) (src : Nat) : POp → Int × Int → Int × Int
  | .set a b, _ => (a.ev ids m src, b.ev ids m src)
  | .mod a b, pt => (pt.1 + a.ev ids m src, pt.2 + b.ev ids m src)
  | .sw, pt => (pt.2, pt.1)


/-! ## 612.1-612.2 word model for P/T selectors: colour words and subtype words (basic land types, creature
types) of the SOURCE's rules text, read through the source's layer-3 substitutions (CV.txt, `wordOf`) -/

/-- use codes of text words: a colour word (value = colour bit index 0-4), a subtype word (value = subtype id) -/
def wCol : Nat := 1000001
def wSub : Nat := 1000002

/-- a colour requirement (bit set) read through the source's colour-word substitutions -/
def xcol (src : CV) (b : Nat) : Nat :=
  (List.range 5).foldl (fun acc i => if b.testBit i then acc ||| (1 <<< wordOf src wCol i) else acc) 0

/-- a structured selector written in words: card types (not text-changeable), colour words, subtype words -/
structure PSel where
  ctype : Nat
  col : Nat
  subs : List Nat

/-- the selector as the source's CURRENT text reads it (612.2: a text-changing effect on the source changes which
objects its ability selects) -/
def PSel.ok (s : PSel) (src obj : CV) : Bool :=
  obj.bf && (obj.ty.ctype &&& s.ctype) == s.ctype && (obj.col &&& xcol src s.col) == xcol src s.col &&
    s.subs.all fun w => obj.ty.subs.contains (wordOf src wSub w)
def monarchTag : Nat := 63

def titleSeatInGame (players : List SB.Pl) (seat : Nat) : Bool :=
  (players[seat]?).any (!·.lost)

def nextTitleSeat (players : List SB.Pl) (active : Nat) : Option Nat :=
  ((List.range players.length).map (fun offset => (active + 1 + offset) % players.length)).find?
    (titleSeatInGame players)

/-- Read a player designation and apply its succession rule when the
recorded holder has left the game. -/
def titleHolder (ext : Nat → List (List Int)) (players : List SB.Pl)
    (active tag : Nat) : Option Nat :=
  match (ext tag).getLast? with
  | some (recorded :: _) =>
    if titleSeatInGame players recorded.toNat then some recorded.toNat
    else if titleSeatInGame players active then some active
    else nextTitleSeat players active
  | _ => none

/-- a static P/T ability as card data in the row language: its sublayer, whether it affects only its source,
whether it excludes its source, the selector (source value, object value), the change -/
structure PAb where
  sub : Layer
  self : Bool
  other : Bool
  sel : CV → CV → Bool
  /-- when set, the selector is this worded one (612), not `sel` -/
  ws : Option PSel := none
  op : POp
  /-- 613.6: parts of one ability in different sublayers share a group number; the `stamp` part (applied first)
  records the objects it applies to, the `fromLock` parts apply to exactly those, even if the ability is gone -/
  grp : Nat := 0
  stamp : Bool := false
  fromLock : Bool := false
  requiresSolved : Bool := false
  levelBand : Option (Nat × Option Nat) := none
  attachedOnly : Bool := false
  monarchOp : Option (Nat → POp) := none

/-- ONE P/T row type -/
structure PRow where
  layer : Layer
  tgt : Int
  ts : Nat
  cda : Bool
  res : Bool
  alive : M PV → Bool
  need : M PV → Nat → Bool
  f : M PV → Int × Int → Int × Int
  lk : Option (Nat × Nat × Nat) := none

def PRow.hits (r : PRow) (m : M PV) (i : Nat) : Bool := if 0 ≤ r.tgt then i == r.tgt.toNat else r.need m i
def PRow.g (r : PRow) (m : M PV) : M PV := fun j =>
  if r.alive m && r.hits m j then ((m j).1, ⟨r.f m (m j).2.pt, (m j).2.lk ++ r.lk.toList⟩) else m j
def PRow.ce (k : Nat) (r : PRow) : CEff (M PV) := ⟨r.layer, r.ts, if r.res then 2 else 0, k, r.g⟩

def pRowOf (rs : List PRow) (e : CEff (M PV)) : Option PRow := rs[e.pos]?

/-- 613.8a(b): e depends on o when applying o changes e's existence, what it applies to, or what it does to any
object (its change of that object's current P/T) -/
def depP (ids : List Nat) (rs : List PRow) (m : M PV) (e o : CEff (M PV)) : Bool :=
  match pRowOf rs e with
  | some r => r.alive m != r.alive (o.f m) || ids.any (fun i => r.hits m i != r.hits (o.f m) i) ||
      ids.any fun i => r.f m (m i).2.pt != r.f (o.f m) (m i).2.pt
  | none => false

def cdaP (rs : List PRow) (e : CEff (M PV)) : Bool := (pRowOf rs e).any (·.cda)

def pCes (rs : List PRow) : List (CEff (M PV)) := rs.zipIdx.map fun p => PRow.ce p.2 p.1

/-- THE LAYER-7 STAGES of the pass: 7a-7d over the rows, 613.3 / 613.7 / 613.8 by the generic pass -/
def uPT (ids : List Nat) (rs : List PRow) (m : M PV) : M PV :=
  LayerPass.charPass (depP ids rs) (cdaP rs) m (order (pCes rs))

/-! ## The rows of a game -/

/-- the P/T store tag (= LayerStore.tag, kernel/notes/ext-tags.md) -/
def ptTag : Nat := 41

def subOf (k : Int) : Layer :=
  if k = 0 || k = 3 || k = 4 then .ptSet else if k = 1 then .ptMod else .ptSwitch

def kOp (k a b : Int) : Int × Int → Int × Int :=
  if k = 0 then fun _ => (a, b)
  else if k = 1 then fun pt => (pt.1 + a, pt.2 + b)
  else if k = 3 then fun pt => (a, pt.2)
  else if k = 4 then fun pt => (pt.1, b)
  else fun pt => (pt.2, pt.1)

/-- a P/T store row (tag 41) as a pass row; a sourced row exists while its source is on the battlefield in the
pass (604.2) -/
def storeRow (cl : Nat) : List Int → Option PRow
  | [obj, k, a, b, ts, st] =>
    if decide (st < 0) || decide (st = (cl : Int)) then
      some ⟨subOf k, obj, ts.toNat, false, true, fun _ => true, fun _ _ => false, fun _ => kOp k a b, none⟩ else none
  | [obj, k, a, b, ts, st, src] =>
    if decide (st < 0) || decide (st = (cl : Int)) then
      some ⟨subOf k, obj, ts.toNat, false, decide (src < 0), fun m => decide (src < 0) || (m src.toNat).1.bf,
        fun _ _ => false, fun _ => kOp k a b, none⟩ else none
  | _ => none

/-- 613.4b: Game.pteffs as 7b rows -/
def pteRow (e : Nat × Int × Int × Bool) : PRow :=
  ⟨.ptSet, e.1, 0, false, true, fun _ => true, fun _ _ => false, fun _ _ => (e.2.1, e.2.2.1), none⟩

/-- 613.4c: an object's plus-one / minus-one counters as a 7c row -/
def ctrRow (x : GO) : PRow :=
  ⟨.ptMod, x.p.id, 0, false, true, fun _ => true, fun _ _ => false,
   fun _ pt => (pt.1 + ((x.p.plus : Int) - x.p.minus), pt.2 + ((x.p.plus : Int) - x.p.minus)), none⟩

/-- whether a value currently has ability instance (nm, k) of the table -/
def hasI {β : Type} (tab : Nat → List β) (v : CV) (nm k : Nat) : Bool :=
  (abOf tab v).any fun x => x.1 == nm && x.2.1 == k

def nub : List Nat → List Nat
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l

/-- the card names whose abilities an object can have in the pass: layer-1 names and rank-13 grants -/
def names (g : Game) : List Nat :=
  nub ((g.objs.map fun x => (l1 g x.p).name) ++
    (abilityLines g).filterMap fun r => match r with
      | _ :: rk :: _ :: nm :: _ => if rk == abRk then some nm.toNat else none
      | _ => none)

def tsOf (g : Game) (j : Nat) : Nat := ((g.objs.find? (·.p.id == j)).map (·.p.ts)).getD 0

/-- instance (nm, k) = ability a of object j as a pass row; 613.6 lock key (j, nm, a.grp) -/
private def solvedSource (g : Game) (id : Nat) : Bool :=
  (g.objs.any (fun o => o.p.id == id && onBf o && o.p.des.contains .solved)) && !(g.out.any (·.1 == id))

def levelBandOn (g : Game) (source : Nat) : Option (Nat × Option Nat) → Bool
  | none => true
  | some (low, high) =>
    (g.objs.find? (fun o => o.p.id == source && onBf o)).any (fun o =>
      CtrKinds.band low high o.p)

/-- The attachment link used by a continuous effect. It names a
battlefield object; the layer pass checks the recipient's current type. -/
def attachedRecipient (g : Game) (source target : Nat) : Bool :=
  (g.objs.find? (fun o => o.p.id == source && onBf o)).any
    (fun o => o.p.attached == some target)

/-- Face-up command-zone cards and emblems with functioning abilities
can supply configured static power and toughness rows. Schemes still
in the scheme deck do not function. -/
def staticCommandSource (g : Game) (source : Nat) : Bool :=
  (objById g source).any fun o =>
    faceUpPlanarSource g o ||
      (o.zone == .command && !downNow g o.p.id &&
        (o.emblem || o.p.hasType SB.CT.vanguard || o.p.hasType SB.CT.conspiracy ||
          (o.p.hasType SB.CT.scheme && (g.ext faceUpCommandTag).any fun
            | 1 :: _ :: ids => ids.contains (Int.ofNat source)
            | _ => false)))

/-- 801.18: face-up planar sources ignore influence unless the current
game is Grand Melee. Ordinary sources use the live layer controller. -/
def staticSourceInRange (g : Game) (values : M PV) (source target : Nat) : Bool :=
  let controller := (values source).1.ctrl
  let targetController := (values target).1.ctrl
  combatSeatInRange g controller targetController ||
    ((values target).1.bf && (objById g target).any (fun o =>
      battlefieldPermanentInRange g controller { o.p with ctrl := targetController })) ||
    (objById g source).any (fun o => faceUpPlanarSource g o && planarTriggerExempt g o)

/-- 801.11: static power and toughness counts use the ability source's
controller from the current layer pass. -/
def staticCountIds (ids : List Nat) (g : Game) (values : M PV) (source : Nat) : List Nat :=
  if (combatRange g (values source).1.ctrl).isNone then ids
  else ids.filter (staticSourceInRange g values source)

theorem mem_staticCountIds (ids : List Nat) (g : Game) (values : M PV) (source id : Nat) :
    id ∈ staticCountIds ids g values source ↔ id ∈ ids ∧ staticSourceInRange g values source id = true := by
  cases range : combatRange g (values source).1.ctrl <;>
    simp [staticCountIds, staticSourceInRange, combatSeatInRange, range]

theorem static_battle_recipient_in_range (g : Game) (values : M PV) (source target : Nat) (battle : GO)
    (onBattlefield : (values target).1.bf = true)
    (found : objById g target = some battle)
    (inRange : battlefieldPermanentInRange g (values source).1.ctrl
      { battle.p with ctrl := (values target).1.ctrl } = true) :
    staticSourceInRange g values source target = true := by
  simp [staticSourceInRange, onBattlefield, found, inRange]

theorem planar_static_unrestricted (g : Game) (values : M PV) (source target : Nat) (plane : GO)
    (found : objById g source = some plane)
    (up : faceUpPlanarSource g plane = true) (exempt : planarTriggerExempt g plane = true) :
    staticSourceInRange g values source target = true := by
  simp [staticSourceInRange, found, up, exempt]

def abRow (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat) (a : PAb) : PRow :=
  let monarchOp := a.monarchOp.bind fun op => (titleHolder g.ext g.pls g.apl monarchTag).map op
  ⟨a.sub, if a.self then (j : Int) else -1, tsOf g j, a.sub == .ptCDA, false,
   fun m => if a.fromLock then ids.any (fun i => (m i).2.lk.contains (j, nm, a.grp))
            else (a.monarchOp.isNone || monarchOp.isSome) &&
                 hasI ptab (m j).1 nm k && (a.sub == .ptCDA || (m j).1.bf || staticCommandSource g j) &&
                 (!a.requiresSolved || solvedSource g j) && levelBandOn g j a.levelBand,
   fun m i => if a.fromLock then (m i).2.lk.contains (j, nm, a.grp) else (!a.other || i != j) &&
     staticSourceInRange g m j i &&
     (!a.attachedOnly || (attachedRecipient g j i && (m i).1.bf)) &&
     (match a.ws with | some s => s.ok (m j).1 (m i).1 | none => a.sel (m j).1 (m i).1),
   fun m pt => (monarchOp.getD a.op).ap (staticCountIds ids g m j) m j pt, if a.stamp then some (j, nm, a.grp) else none⟩

/-- A configured face-up command source supplies its ordinary static
row when the layer-six ability and the row's conditions are present. -/
theorem command_abRow_active (ptab : Nat → List PAb) (ids : List Nat) (g : Game)
    (source name index : Nat) (a : PAb) (values : M PV)
    (command : staticCommandSource g source = true) (printed : hasI ptab (values source).1 name index = true)
    (unlocked : a.fromLock = false) (independent : a.monarchOp = none)
    (solved : a.requiresSolved = false) (level : a.levelBand = none) :
    (abRow ptab ids g source name index a).alive values = true := by
  simp [abRow, command, printed, unlocked, independent, solved, level, levelBandOn]

def absRows (ptab : Nat → List PAb) (g : Game) : List PRow :=
  (objIds g).flatMap fun j => (names g).flatMap fun nm =>
    (ptab nm).zipIdx.map fun p => abRow ptab (objIds g) g j nm p.2 p.1

/-- The subtype ID for Vehicle cards in the engine's subtype table. -/
def vehicleSubtype : Nat := 9003

/-- 123.8: a battlefield holder must be a creature. Away from the
battlefield the holder must be a creature or Vehicle card. -/
def stickerPTOk (o : GO) (v : CV) : Bool :=
  if onBf o then v.ty.cre else !o.token && (v.ty.cre || v.ty.subs.contains vehicleSubtype)

def stickerPRow (g : Game) (record : List Int) : Option PRow :=
  let holder := StickerTrace.holder g.evs record
  if record.getD 2 0 == 2 && 0 ≤ holder &&
      (1 ≤ record.getD 8 0 || holder != record.getD 3 (-1)) then
    let id := holder.toNat
    (g.objs.find? (fun o => o.p.id == id && o.zone != .phased && !(g.out.any (·.1 == id)))).map fun o =>
      ⟨.ptSet, holder, (record.getD 4 0).toNat, false, true,
        fun m => stickerPTOk o (m id).1, fun _ _ => false,
        fun _ _ => (record.getD 5 0, record.getD 6 0), none⟩
  else none

theorem stickerPRow_layer (g : Game) (record : List Int) (row : PRow)
    (decoded : stickerPRow g record = some row) :
    row.layer = .ptSet ∧ row.ts = (record.getD 4 0).toNat := by
  simp only [stickerPRow] at decoded
  split at decoded
  · simp only [Option.map_eq_some_iff] at decoded
    obtain ⟨_, _, same⟩ := decoded
    cases same
    exact ⟨rfl, rfl⟩
  · cases decoded

theorem stickerPTOk_battlefield (o : GO) (v : CV) (battlefield : onBf o = true) :
    stickerPTOk o v = v.ty.cre := by simp [stickerPTOk, battlefield]

def stationPowerRows (g : Game) : List PRow :=
  match stationForms g with
  | [] => []
  | forms@(_ :: _) => g.objs.filterMap fun o =>
    (stationFormFor forms g o).map fun form =>
      ⟨.ptSet, (o.p.id : Int), o.p.ts, false, false,
        fun m => (m o.p.id).1.bf, fun _ _ => false, fun _ _ => (form.power, form.toughness), none⟩

def pRows (ptab : Nat → List PAb) (g : Game) : List PRow :=
  g.pteffs.map pteRow ++ (g.ext ptTag).filterMap (storeRow g.cleanups) ++ g.objs.map ctrRow ++
    absRows ptab g ++ (g.ext StickerTrace.tag).filterMap (stickerPRow g) ++ stationPowerRows g

theorem sticker_pass_row (ptab : Nat → List PAb) (g : Game) (record : List Int) (row : PRow)
    (placed : record ∈ g.ext StickerTrace.tag) (decoded : stickerPRow g record = some row) :
    row ∈ pRows ptab g ∧ row.layer = .ptSet ∧ row.ts = (record.getD 4 0).toNat := by
  exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨record, placed, decoded⟩)),
    stickerPRow_layer g record row decoded⟩

/-! ## The whole pass and the P/T reader -/
/-- forget stored power / toughness (the records layer 7 writes) -/
def eraseO (o : GO) : GO := { o with p := { o.p with power := 0, tough := 0 } }
def erase (g : Game) : Game := { g with objs := g.objs.map eraseO }

theorem eraseO_upd (q) (g : Game) (o : GO) : eraseO (Gm.upd q g o) = eraseO o := rfl

theorem erase_setPT (q) (g : Game) : erase (Gm.setPT q g) = erase g := by
  unfold erase Gm.setPT; simp only [List.map_map]; rfl

theorem upd_upd (pt) (g g' : Game) (o : GO) (h : pt g' (Gm.upd pt g o) = pt g o) :
    Gm.upd pt g' (Gm.upd pt g o) = Gm.upd pt g o := by
  generalize hx : Gm.upd pt g o = x at h
  subst hx; unfold Gm.upd at h; unfold Gm.upd; rw [h]

/-- any P/T rule that ignores stored P/T is idempotent -/
theorem idem_of_dep (pt : Game → GO → Nat × Int)
    (hd : ∀ q (g : Game) (o : GO), pt (Gm.setPT q g) (Gm.upd q g o) = pt g o) (g : Game) :
    Gm.setPT pt (Gm.setPT pt g) = Gm.setPT pt g := by
  conv => lhs; unfold Gm.setPT
  simp only [List.map_map]
  unfold Gm.setPT; congr 1
  apply List.map_congr_left; intro o _
  exact upd_upd _ _ _ _ (hd _ g o)


/-- the layer-7 start: each object's layer-1..6 value and its layer-1 (copiable) P/T -/
def pBase (base : Nat → Int × Int) (g : Game) (v : M CV) : M PV := fun j => (v j, ⟨ptB base g j, []⟩)

/-- THE ONE PASS, layers 1-7: layers 1-6 (`uNow`), then 7a-7d -/
def uAll (tb : Nat → TyV) (base : Nat → Int × Int) (ptab : Nat → List PAb) (g : Game) (o : GO) : M PV :=
  uPT (objIds g) (pRows ptab g) (pBase base g (uNow tb g o))

/-- 604.7: changing the last-known object records leaves the live layer
pass unchanged, including the static power and toughness rows. -/
theorem uAll_ignores_lki (tb : Nat → TyV) (base : Nat → Int × Int)
    (ptab : Nat → List PAb) (g : Game) (o : GO) (last : List SB.Perm) :
    uAll tb base ptab { g with lki := last } o = uAll tb base ptab g o := by
  rfl

def stationOffBattlefield (g : Game) (o : GO) : Bool :=
  !onBf o && (stationForms g).any (fun form => form.name == (l1k g o).name)

/-- THE P/T READER of the loop: the P/T projection of the one pass, on the game with stored P/T erased (the
records are layer 7's own output). R13 (208.3, 301.7): a PERMANENT that is not a creature after layer 4 of the same
pass has no power or toughness (0, 0), even with a printed P/T (a Vehicle); off the battlefield printed P/T stay (208.3) -/
def ptA (base : Nat → Int × Int) (ptab : Nat → List PAb) : Game → GO → Nat × Int := fun g o =>
  let w := uAll g.tbase base ptab (erase g) (eraseO o) o.p.id
  if (onBf o && !w.1.ty.cre) || stationOffBattlefield (erase g) (eraseO o) then
    (0, 0) else (w.2.pt.1.toNat, w.2.pt.2)

#guard
  let permanent (id controller type : Nat) : GO :=
    { owner := controller, zone := .battlefield
      p := { id, ctrl := controller, name := id, tough := 2, damage := 0, dt := false,
             legend := false, ctype := 2 ^ type } }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let artifact := permanent 10 0 SB.CT.artifact
  let nearby := permanent 12 1 SB.CT.creature
  let distant := permanent 13 2 SB.CT.creature
  let effect : PAb :=
    let count := PE.cnt (fun _ candidate => candidate.bf && candidate.ty.cre) true
    { sub := .ptMod, self := false, other := false, sel := fun _ target => target.bf && target.ty.cre
      op := .mod count count }
  let table := fun name => if name == 10 then [effect] else []
  let board : Game :=
    { objs := [artifact, permanent 11 0 SB.CT.creature, nearby, distant, permanent 14 2 SB.CT.creature]
      pls := List.replicate 4 player, fresh := 15
      tbase := fun name => if name == 10 then ⟨2 ^ SB.CT.artifact, false, []⟩
        else ⟨2 ^ SB.CT.creature, true, []⟩ }
  let limited := withCombatRanges board (fun _ => some 1)
  ptA (fun _ => (2, 2)) table limited nearby == (4, 4) &&
    ptA (fun _ => (2, 2)) table limited distant == (2, 2) &&
    ptA (fun _ => (2, 2)) table board nearby == (6, 6)

#guard
  let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let creature : SB.Perm :=
    { id := 2, name := 2, ctrl := 2, tough := 2, damage := 0, dt := false, legend := false,
      creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let distant : GO := { zone := .battlefield, p := creature, owner := 2 }
  let localCreature : GO := { zone := .battlefield, p := { creature with id := 1, ctrl := 0 } }
  let planarFace : SB.Perm :=
    { creature with id := 3, name := 3, ctrl := 0, creatureOrBattle := false, ctype := 2 ^ SB.CT.plane }
  let plane : GO := { zone := .command, p := planarFace }
  let bonus : PAb :=
    let count := PE.cnt (fun _ target => target.bf && target.ty.cre) true
    { sub := .ptMod, self := false, other := false,
      sel := fun _ target => target.bf && target.ty.cre, op := .mod count count }
  let board := withCombatRanges
    { objs := [plane, localCreature, distant], pls := List.replicate 4 seat, fresh := 4,
      tbase := fun name => if name == 3 then ⟨2 ^ SB.CT.plane, false, []⟩ else ⟨2 ^ SB.CT.creature, true, []⟩,
      ext := fun tag => if tag == planeswalkingRowTag then [[0]]
        else if tag == faceUpCommandTag then [[0, 0, 3]] else [] } (fun _ => some 1)
  let pt := ptA (fun _ => (2, 2)) (fun name => if name == 3 then [bonus] else [])
  let hidden := { board with down := [(3, ((0, 0), 0))] }
  let melee := setGrandMelee board
  pt board distant == (4, 4) && pt melee distant == (2, 2) && pt melee localCreature == (3, 3) &&
    pt hidden distant == (2, 2) && pt hidden localCreature == (2, 2)

#guard
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let permanent : SB.Perm :=
    { id := 2, ctrl := 0, name := 2, tough := 2, damage := 0, dt := false, legend := false }
  let creature : GO := { zone := .battlefield, p := permanent }
  let command (kind : Nat) : GO :=
    { zone := .command, p := { permanent with id := 3, name := 3, ctype := 2 ^ kind } }
  let base (source : GO) : Game :=
    { objs := [source, creature], pls := [live, live], fresh := 4,
      tbase := fun name => if name == 2 then { ctype := 2 ^ SB.CT.creature, cre := true, subs := [] }
        else { ctype := 0, cre := false, subs := [] } }
  let bonus : PAb :=
    { sub := .ptMod, self := false, other := true,
      sel := fun _ target => target.bf && target.ty.cre, op := .mod (.k 1) (.k 1) }
  let pt := ptA (fun _ => (2, 2)) (fun name => if name == 3 then [bonus] else [])
  let scheme := base (command SB.CT.scheme)
  let setInMotion := { scheme with ext := fun tag => if tag == faceUpCommandTag then [[1, 0, 3]] else [] }
  let conspiracy := base (command SB.CT.conspiracy)
  let hidden := { conspiracy with down := [(3, ((0, 0), 0))] }
  pt scheme creature == (2, 2) && pt setInMotion creature == (3, 3) &&
    pt conspiracy creature == (3, 3) && pt hidden creature == (2, 2) &&
    pt (base (command SB.CT.vanguard)) creature == (3, 3)

theorem ptA_dep (base ptab) (q) (g : Game) (o : GO) :
    ptA base ptab (Gm.setPT q g) (Gm.upd q g o) = ptA base ptab g o := by
  unfold ptA; rw [erase_setPT, eraseO_upd]; rfl

/-- THEOREM: recomputing twice = once, for every card table: a legal window P/T rule -/
theorem ptA_idem (base ptab) (g : Game) :
    Gm.setPT (ptA base ptab) (Gm.setPT (ptA base ptab) g) = Gm.setPT (ptA base ptab) g :=
  idem_of_dep _ (ptA_dep base ptab) g

/-- the layer-1..6 part of a value is never changed by a layer-7 row -/
theorem g_fst (r : PRow) (m : M PV) (j : Nat) : (r.g m j).1 = (m j).1 := by
  unfold PRow.g; split <;> rfl

end CR.UNowPT

namespace CR.UNowPT
open CR CR.Gm CR.UNow CR.LayerMap

theorem mem_pCes (rs : List PRow) (e : CEff (M PV)) (h : e ∈ pCes rs) : ∃ k r, rs[k]? = some r ∧ e = PRow.ce k r := by
  unfold pCes at h; obtain ⟨⟨r, k⟩, hk, rfl⟩ := List.mem_map.1 h
  obtain ⟨hk1, hk2⟩ := List.mem_zipIdx' hk
  exact ⟨k, r, by rw [hk2]; exact List.getElem?_eq_getElem hk1, rfl⟩

/-- THEOREM (613.1, layer order): the layer-7 stages never change an object's layer-1..6 value: every
characteristic reader of layers 1-6 (control, text, types, colour, keywords, ability instances) is the
projection of the WHOLE pass `uAll` -/
theorem uAll_fst (tb base ptab) (g : Game) (o : GO) (j : Nat) :
    (uAll tb base ptab g o j).1 = uNow tb g o j := by
  unfold uAll uPT
  have := PassSim.charPass_pres (fun m : M PV => (m j).1) (depP (objIds g) (pRows ptab g)) (cdaP (pRows ptab g))
    (order (pCes (pRows ptab g))) (pBase base g (uNow tb g o)) (by
      intro e he x
      have he' : e ∈ pCes (pRows ptab g) := (List.mem_mergeSort.1 he)
      unfold pCes at he'; obtain ⟨⟨r, k⟩, _, rfl⟩ := List.mem_map.1 he'
      exact g_fst r x j)
  exact this

end CR.UNowPT

/-! ## 613.4 / 613.3 / 613.7 / 613.7n / 613.8 on the layer-7 stages (the generic pass, any rows) -/
namespace CR.UNowPT
open CR CR.Gm CR.UNow CR.LayerMap

theorem pCes_two (a b : PRow) : pCes [a, b] = [PRow.ce 0 a, PRow.ce 1 b] := rfl
theorem pRowOf_0 (a b : PRow) : pRowOf [a, b] (PRow.ce 0 a) = some a := rfl
theorem pRowOf_1 (a b : PRow) : pRowOf [a, b] (PRow.ce 1 b) = some b := rfl

/-- THEOREM (613.4: 7a, 7b, 7c, 7d in order): of two rows in different sublayers the earlier sublayer is applied
first and the later row reads its RESULT, whatever the timestamps -/
theorem uPT_sub (ids : List Nat) (m : M PV) (a b : PRow) (hl : a.layer.rank < b.layer.rank) :
    uPT ids [a, b] m = b.g (a.g m) := by
  unfold uPT
  have ho : order (pCes [a, b]) = [PRow.ce 0 a, PRow.ce 1 b] :=
    LayerMap.order_two _ _ (by simp [before, PRow.ce, hl])
  rw [ho, LayerOrd.charPass_le1]
  · rw [← ho, LayerPass.charPass_order, pCes_two, chars, ← pCes_two, ho]; rfl
  · intro r; simp only [List.filter_cons, List.filter_nil, PRow.ce]
    by_cases h1 : a.layer.rank = r <;> by_cases h2 : b.layer.rank = r <;> simp [h1, h2] <;> omega

theorem uPT_cda_first (ids : List Nat) (base : M PV) (n c : PRow) (hl : n.layer = c.layer)
    (hn : n.cda = false) (hc : c.cda = true) (hts : n.ts < c.ts) :
    uPT ids [n, c] base = n.g (c.g base) := by
  unfold uPT; rw [pCes_two, LayerMap.order_two _ _ (by simp [before, PRow.ce, hl, hts])]
  rw [LayerMap.charPass_one _ _ _ _ n.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [PRow.ce, hl])]
  have h1 : [PRow.ce 0 n, PRow.ce 1 c].filter (cdaP [n, c]) = [PRow.ce 1 c] := by
    simp [cdaP, pRowOf_0, pRowOf_1, hn, hc]
  have h2 : [PRow.ce 0 n, PRow.ce 1 c].filter (fun e => !cdaP [n, c] e) = [PRow.ce 0 n] := by
    simp [cdaP, pRowOf_0, pRowOf_1, hn, hc]
  rw [h1, h2]; rfl

/-- THEOREM (613.7 on the layer-7 stages): two non-CDA rows of one layer on fixed objects apply in timestamp order -/
theorem uPT_ts_order (ids : List Nat) (base : M PV) (a b : PRow) (hl : a.layer = b.layer)
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts < b.ts) (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt)
    (hal : ∀ m, a.alive m = a.alive base) (hbl : ∀ m, b.alive m = b.alive base) (haf : ∀ m p, a.f m p = a.f base p) (hbf : ∀ m p, b.f m p = b.f base p) :
    uPT ids [a, b] base = b.g (a.g base) := by
  unfold uPT; rw [pCes_two, LayerMap.order_two _ _ (by simp [before, PRow.ce, hl, hts])]
  rw [LayerMap.charPass_one _ _ _ _ a.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [PRow.ce, hl])]
  have h1 : [PRow.ce 0 a, PRow.ce 1 b].filter (cdaP [a, b]) = [] := by simp [cdaP, pRowOf_0, pRowOf_1, ha, hb]
  have h2 : [PRow.ce 0 a, PRow.ce 1 b].filter (fun e => !cdaP [a, b] e) = [PRow.ce 0 a, PRow.ce 1 b] := by
    simp [cdaP, pRowOf_0, pRowOf_1, ha, hb]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  have dz : ∀ m o, LayerPass.depA (depP ids [a, b]) (cdaP [a, b]) m (PRow.ce 0 a) o = false := by
    intro m o; simp [LayerPass.depA, depP, pRowOf_0, PRow.hits, hta, hal, haf]
  have dz1 : ∀ m o, LayerPass.depA (depP ids [a, b]) (cdaP [a, b]) m (PRow.ce 1 b) o = false := by
    intro m o; simp [LayerPass.depA, depP, pRowOf_1, PRow.hits, htb, hbl, hbf]
  generalize hD : LayerPass.depA (depP ids [a, b]) (cdaP [a, b]) = D
  rw [hD] at dz dz1
  have bt : better D base [PRow.ce 0 a, PRow.ce 1 b] (PRow.ce 0 a) (PRow.ce 1 b) = true := by
    simp only [better, depRank, ready, List.any_cons, List.any_nil, dz, dz1, Bool.and_false, Bool.or_false, Bool.not_false, if_true]
    simp [PRow.ce, Nat.le_of_lt hts]
  show (sched D 2 base [PRow.ce 0 a, PRow.ce 1 b]).1 = _
  simp only [sched, takeBest, bt, ite_true]
  rfl

/-- THEOREM (613.8a-b on the layer-7 stages): b (older) applies to objects chosen by their current value and a changes
which objects that is, while b changes neither a's existence nor what a applies to: a is applied FIRST -/
theorem uPT_dep_first (ids : List Nat) (base : M PV) (b a : PRow) (hl : b.layer = a.layer)
    (hb : b.cda = false) (ha : a.cda = false) (hts : b.ts < a.ts)
    (hd : ∃ j ∈ ids, b.hits base j ≠ b.hits (a.g base) j)
    (hi : ∀ j ∈ ids, a.hits (b.g base) j = a.hits base j) (hia : a.alive (b.g base) = a.alive base) (haf : ∀ m p, a.f m p = a.f base p) :
    uPT ids [b, a] base = b.g (a.g base) := by
  unfold uPT; rw [pCes_two, LayerMap.order_two _ _ (by simp [before, PRow.ce, hl, hts])]
  rw [LayerMap.charPass_one _ _ _ _ b.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [PRow.ce, hl])]
  have h1 : [PRow.ce 0 b, PRow.ce 1 a].filter (cdaP [b, a]) = [] := by simp [cdaP, pRowOf_0, pRowOf_1, hb, ha]
  have h2 : [PRow.ce 0 b, PRow.ce 1 a].filter (fun e => !cdaP [b, a] e) = [PRow.ce 0 b, PRow.ce 1 a] := by
    simp [cdaP, pRowOf_0, pRowOf_1, hb, ha]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  generalize hD : LayerPass.depA (depP ids [b, a]) (cdaP [b, a]) = D
  have dab : D base (PRow.ce 1 a) (PRow.ce 0 b) = false := by
    subst hD
    have hany : (ids.any fun j => a.hits base j != a.hits ((PRow.ce 0 b).f base) j) = false := by
      simp only [List.any_eq_false]; intro j hj; simp [PRow.ce, hi j hj]
    have hu := pRowOf_1 b a
    simp only [LayerPass.depA, depP, hu]
    simp only [PRow.ce] at hany ⊢
    simp [hany, hia, haf]
  have dba : D base (PRow.ce 0 b) (PRow.ce 1 a) = true := by
    subst hD
    obtain ⟨j, hj, hne⟩ := hd
    have hany : (ids.any fun j => b.hits base j != b.hits ((PRow.ce 1 a).f base) j) = true :=
      List.any_eq_true.2 ⟨j, hj, by simpa [PRow.ce] using hne⟩
    simp only [LayerPass.depA, depP, cdaP, pRowOf_0, pRowOf_1, hany, ha, hb, Option.any_some, Bool.or_true, Bool.and_true]
    simp [PRow.ce, hl]
  have ra : ready D base [PRow.ce 0 b, PRow.ce 1 a] (PRow.ce 1 a) = true := by
    simp only [ready, List.any_cons, List.any_nil, dab, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.not_false]
  have rb : ready D base [PRow.ce 0 b, PRow.ce 1 a] (PRow.ce 0 b) = false := by
    have hne : ((PRow.ce 1 a).ts != (PRow.ce 0 b).ts) = true := by simp [PRow.ce]; omega
    simp only [ready, List.any_cons, List.any_nil, dba, hne, bne_self_eq_false, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true]
  have bt : better D base [PRow.ce 0 b, PRow.ce 1 a] (PRow.ce 0 b) (PRow.ce 1 a) = false := by
    simp [better, depRank, ra, rb]; split <;> simp
  show (sched D 2 base [PRow.ce 0 b, PRow.ce 1 a]).1 = _
  simp only [sched, takeBest, bt, Bool.false_eq_true, ite_false]
  rfl

/-- THEOREM (613.7n on the layer-7 stages): two rows of one layer with the SAME timestamp on fixed objects, one from a
static ability (res = false), one from a resolving spell or ability: the static ability's effect is applied first,
whatever the store order -/
theorem uPT_static_first (ids : List Nat) (base : M PV) (b a : PRow) (hl : a.layer = b.layer)
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts = b.ts) (hra : a.res = false) (hrb : b.res = true)
    (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt)
    (hal : ∀ m, a.alive m = a.alive base) (hbl : ∀ m, b.alive m = b.alive base) (haf : ∀ m p, a.f m p = a.f base p) (hbf : ∀ m p, b.f m p = b.f base p) :
    uPT ids [b, a] base = b.g (a.g base) := by
  unfold uPT; rw [pCes_two]
  have ho : order [PRow.ce 0 b, PRow.ce 1 a] = [PRow.ce 1 a, PRow.ce 0 b] := by
    unfold order; simp [List.mergeSort, List.merge, before, PRow.ce, hl, hts, hra, hrb]
  rw [ho]
  rw [LayerMap.charPass_one _ _ _ _ a.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [PRow.ce, hl])]
  have h1 : [PRow.ce 1 a, PRow.ce 0 b].filter (cdaP [b, a]) = [] := by simp [cdaP, pRowOf_0, pRowOf_1, ha, hb]
  have h2 : [PRow.ce 1 a, PRow.ce 0 b].filter (fun e => !cdaP [b, a] e) = [PRow.ce 1 a, PRow.ce 0 b] := by
    simp [cdaP, pRowOf_0, pRowOf_1, ha, hb]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  have dz : ∀ m o, LayerPass.depA (depP ids [b, a]) (cdaP [b, a]) m (PRow.ce 1 a) o = false := by
    intro m o; simp [LayerPass.depA, depP, pRowOf_1, PRow.hits, hta, hal, haf]
  have dz1 : ∀ m o, LayerPass.depA (depP ids [b, a]) (cdaP [b, a]) m (PRow.ce 0 b) o = false := by
    intro m o; simp [LayerPass.depA, depP, pRowOf_0, PRow.hits, htb, hbl, hbf]
  generalize hD : LayerPass.depA (depP ids [b, a]) (cdaP [b, a]) = D
  rw [hD] at dz dz1
  have bt : better D base [PRow.ce 1 a, PRow.ce 0 b] (PRow.ce 1 a) (PRow.ce 0 b) = true := by
    simp only [better, depRank, ready, List.any_cons, List.any_nil, dz, dz1, Bool.and_false, Bool.or_false, Bool.not_false, if_true]
    simp [PRow.ce, hts, hra, hrb]
  show (sched D 2 base [PRow.ce 1 a, PRow.ce 0 b]).1 = _
  simp only [sched, takeBest, bt, ite_true]
  rfl

/-- one store row alone on the pass -/
theorem uPT_one (ids : List Nat) (base : M PV) (r : PRow) : uPT ids [r] base = r.g base := by
  unfold uPT
  have hc1 : pCes [r] = [PRow.ce 0 r] := rfl
  have ho : order [PRow.ce 0 r] = [PRow.ce 0 r] := by simp [order]
  rw [hc1, ho, LayerMap.charPass_one _ _ _ _ r.layer (by simp [PRow.ce])]
  cases hc : r.cda
  · have h1 : [PRow.ce 0 r].filter (cdaP [r]) = [] := by simp [cdaP, pRowOf, PRow.ce, hc]
    have h2 : [PRow.ce 0 r].filter (fun e => !cdaP [r] e) = [PRow.ce 0 r] := by simp [cdaP, pRowOf, PRow.ce, hc]
    rw [h1, h2]; rfl
  · have h1 : [PRow.ce 0 r].filter (cdaP [r]) = [PRow.ce 0 r] := by simp [cdaP, pRowOf, PRow.ce, hc]
    have h2 : [PRow.ce 0 r].filter (fun e => !cdaP [r] e) = [] := by simp [cdaP, pRowOf, PRow.ce, hc]
    rw [h1, h2]; rfl


/-! ## Static P/T abilities in the pass: existence read on the layer-6 result (613.1 order, 611.3b, 604.2) -/

/-- A non-CDA static P/T ability outside the battlefield needs a
face-up command-zone source. -/
theorem abRow_off (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat) (a : PAb) (m : M PV) (hfl : a.fromLock = false)
    (hc : (a.sub == .ptCDA) = false) (hb : (m j).1.bf = false) (notCommand : staticCommandSource g j = false) :
    (abRow ptab ids g j nm k a).g m = m := by
  funext i
  simp [PRow.g, abRow, hc, hb, hfl, notCommand]

/-- THEOREM (613.1 layer order: layer 6 before layer 7): an instance the object's layer-1..6 value no longer has
(lost all abilities, lost this one, 305.7 land-type change, face down) applies no layer-7 effect, whatever its
timestamp: P/T abilities exist exactly as the pass's layer-6 result says -/
theorem abRow_lost (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat) (a : PAb) (m : M PV) (hfl : a.fromLock = false)
    (h : hasI ptab (m j).1 nm k = false) : (abRow ptab ids g j nm k a).g m = m := by
  funext i; simp [PRow.g, abRow, h, hfl]

/-- 702.169b: a static P/T effect configured as Solved stays inactive
until its source has the designation. -/
theorem solvedAbRow_off (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat)
    (a : PAb) (m : M PV) (hfl : a.fromLock = false)
    (restricted : a.requiresSolved = true) (unsolved : solvedSource g j = false) :
    (abRow ptab ids g j nm k a).g m = m := by
  funext i
  simp only [PRow.g, abRow, hfl, Bool.false_eq_true, ite_false, restricted, Bool.not_true,
    Bool.false_or, unsolved, Bool.and_false, Bool.false_and]

/-- 726.5: a configured monarch-dependent static P/T ability does
nothing in a game with no monarch, even if its source otherwise exists. -/
theorem monarchAbRow_off (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat)
    (a : PAb) (m : M PV) (op : Nat → POp)
    (dependent : a.monarchOp = some op) (unlocked : a.fromLock = false)
    (noMonarch : titleHolder g.ext g.pls g.apl monarchTag = none) :
    (abRow ptab ids g j nm k a).g m = m := by
  funext target
  simp [PRow.g, abRow, dependent, unlocked, noMonarch]

theorem monarchAbRow_reads_holder (ptab : Nat → List PAb) (ids : List Nat) (g : Game)
    (j nm k seat : Nat) (a : PAb) (op : Nat → POp) (m : M PV) (pt : Int × Int)
    (dependent : a.monarchOp = some op)
    (monarch : titleHolder g.ext g.pls g.apl monarchTag = some seat) :
    (abRow ptab ids g j nm k a).f m pt = (op seat).ap (staticCountIds ids g m j) m j pt := by
  simp [abRow, dependent, monarch]

/-- The source's level counter range gates its layer-7 effect. -/
theorem levelBandRow_off (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat)
    (a : PAb) (m : M PV) (unlocked : a.fromLock = false)
    (outside : levelBandOn g j a.levelBand = false) : (abRow ptab ids g j nm k a).g m = m := by
  funext i
  simp [PRow.g, abRow, unlocked, outside]

/-- THEOREM (611.3c on the pass): a static P/T ability's affected set is read on the CURRENT values (layers 1-6
of this pass and the earlier 7x rows): an object is affected exactly when the selector holds of (source value,
object value), the source excluded for "other" -/
theorem abRow_hits (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat) (a : PAb) (m : M PV) (hfl : a.fromLock = false)
    (hs : a.self = false) (hn : a.ws = none) (unrestricted : a.attachedOnly = false) (i : Nat) :
    (abRow ptab ids g j nm k a).hits m i =
      ((!a.other || i != j) && staticSourceInRange g m j i && a.sel (m j).1 (m i).1) := by
  simp [PRow.hits, abRow, hs, hfl, hn, unrestricted]

/-- A bonus for the currently equipped or enchanted creature. It
uses the attachment itself even if the source loses its original subtype. -/
def attachedBonus (power toughness : Int) : PAb :=
  { sub := .ptMod, self := false, other := true, sel := fun _ host => host.ty.cre,
    op := .mod (.k power) (.k toughness), attachedOnly := true }

theorem attachedBonus_target (ptab : Nat → List PAb) (ids : List Nat) (g : Game)
    (source nm k target : Nat) (power toughness : Int) (m : M PV)
    (distinct : target ≠ source) :
    (abRow ptab ids g source nm k (attachedBonus power toughness)).hits m target =
      (staticSourceInRange g m source target &&
        attachedRecipient g source target && (m target).1.bf && (m target).1.ty.cre) := by
  simp [attachedBonus, PRow.hits, abRow, distinct, Bool.and_assoc]

/-- THEOREM (value expressions read the live view): "+1/+1 for each [selector]" counts on the current map -/
theorem cnt_ev (ids : List Nat) (m : M PV) (src : Nat) (s : CV → CV → Bool) :
    (PE.cnt s true).ev ids m src = ((ids.filter fun i => i != src && s (m src).1 (m i).1).length : Int) := by
  simp [PE.ev]

/-- the start of layer 7 is the layer-6 result of the same pass, with the copiable (layer-1) P/T -/
theorem pBase_fst (base : Nat → Int × Int) (g : Game) (v : M CV) (j : Nat) : (pBase base g v j).1 = v j := rfl


/-- THEOREM (613.4, general: any game, any card table): in the layer-7 list of the one pass a row of a later
sublayer (7a < 7b < 7c < 7d) is never placed before a row of an earlier one, whatever the timestamps -/
theorem sub_order (ptab : Nat → List PAb) (g : Game) (a b : PRow) (ka kb : Nat)
    (hab : [PRow.ce kb b, PRow.ce ka a].Sublist (order (pCes (pRows ptab g))))
    (hl : a.layer.rank < b.layer.rank) : False := by
  have := (order_sorted _).sublist hab
  simp [List.pairwise_cons, before, PRow.ce] at this
  omega

/-- THEOREM (613.4a + 613.3, general): in every sublayer of the one pass's layer 7, for any game, the CDA rows are
applied as one group BEFORE all other rows of that sublayer (the stage's definition, read off the pass) -/
theorem cda_group_first (tb base ptab) (g : Game) (o : GO) :
    uAll tb base ptab g o = (List.range' 1 10).foldl (fun c r =>
      let L := (order (pCes (pRows ptab g))).filter (·.layer.rank == r)
      LayerPass.grp (LayerPass.depA (depP (objIds g) (pRows ptab g)) (cdaP (pRows ptab g)))
        (LayerPass.grp (LayerPass.depA (depP (objIds g) (pRows ptab g)) (cdaP (pRows ptab g))) c
          (L.filter (cdaP (pRows ptab g)))) (L.filter (! cdaP (pRows ptab g) ·)))
      (pBase base g (uNow tb g o)) := rfl


/-! ## Item 1, last gap closed (round 4): the pass reads no P/T record, so every reader agrees
611.2b conditions are no longer evaluated inside the pass (the loop ends failed "for as long as" effects in
trigC, GameValidAllP1.phEnd), and layer 1 reads records with P/T 0 (Gm.l1G / cpNow). Hence the pass on the
P/T-erased game IS the pass on the game: the P/T reader `ptA` and the readers of layers 1-6 project ONE pass. -/

theorem objIds_erase (g : Game) : objIds (erase g) = objIds g := by
  simp [objIds, erase, List.map_map, eraseO]

theorem l1G_erase (g : Game) : l1G (erase g) = l1G g := by
  simp only [l1G, erase, List.map_map]; rfl

theorem lsAllK_erase (g : Game) : lsAllK (erase g) = lsAllK g := by
  unfold lsAllK; rw [l1G_erase]; simp [erase]

theorem find_erase (g : Game) (i : Nat) :
    (erase g).objs.find? (·.p.id == i) = (g.objs.find? (·.p.id == i)).map eraseO := by
  simp only [erase, List.find?_map]; rfl

theorem l1Hit_erase (g : Game) (i : Nat) : l1Hit (erase g) i = l1Hit g i := by
  unfold l1Hit; rw [lsAllK_erase]; rfl

theorem cpNow_erase (g : Game) (x : GO) : cpNow (erase g) (eraseO x) = cpNow g x := by
  unfold cpNow; rw [l1G_erase, lsAllK_erase]; rfl

theorem fdP_noP (g : Game) (i : Nat) (s : SB.Perm) : noP (fdP g i (noP s)) = noP (fdP g i s) := by
  unfold fdP; split <;> rfl

/-- layer 1 of an erased record differs from layer 1 of the record at most in P/T -/
theorem l1_erase (g : Game) (s : SB.Perm) :
    noP (l1 (erase g) (noP s)) = noP (l1 g s) := by
  have hid : (noP s).id = s.id := rfl
  have e1 : ∀ p : SB.Perm, noP { p with id := s.id } = { noP p with id := s.id } := fun _ => rfl
  unfold l1; rw [hid, l1Hit_erase, find_erase]
  split
  · cases h : g.objs.find? (·.p.id == s.id) with
    | none =>
      simp only [Option.map_none]; rw [e1, e1]
      exact congrArg (fun p => { p with id := s.id }) (fdP_noP g s.id s)
    | some x => simp only [Option.map_some, cpNow_erase]; rfl
  · rfl

theorem erG_erase (g : Game) : erG (erase g) = erG g := by
  simp only [erG, erase, List.map_map]; rfl

theorem cvOf_erase (tb : Nat → TyV) (g : Game) (x : GO) : cvOf tb (erase g) (eraseO x) = cvOf tb g x := by
  have hl : noP (l1 (erase g) (eraseO x).p) = noP (l1 g x.p) := l1_erase g x.p
  have hc : (l1 (erase g) (eraseO x).p).color = (l1 g x.p).color := by have := congrArg SB.Perm.color hl; exact this
  have hk : (l1 (erase g) (eraseO x).p).kw = (l1 g x.p).kw := by have := congrArg SB.Perm.kw hl; exact this
  have hn : (l1 (erase g) (eraseO x).p).name = (l1 g x.p).name := by have := congrArg SB.Perm.name hl; exact this
  have hp : (l1 (erase g) (eraseO x).p).kwp = (l1 g x.p).kwp := by have := congrArg SB.Perm.kwp hl; exact this
  have hci : ∀ pl, ctlIn (erase g) pl = ctlIn g pl := by intro pl; simp [ctlIn, erase]; rfl
  have hkey : keyT (erase g) (eraseO x) = eraseO (keyT g x) := by
    unfold keyT l1k; rw [erG_erase]; rfl
  unfold cvOf UNow.baseTypeLine
  rw [show blankCommandCard (erase g) (eraseO x) = blankCommandCard g x from rfl, hkey, hc, hk, hn]
  simp only [kwpBase, hp, ctlBase, hci]
  rfl

theorem uBase_erase (tb : Nat → TyV) (g : Game) (o : GO) : uBase tb (erase g) (eraseO o) = uBase tb g o := by
  funext j; unfold uBase; rw [find_erase]
  show (if j == o.p.id then _ else _) = _
  split
  · exact cvOf_erase tb g o
  · cases g.objs.find? (·.p.id == j) with
    | none => rfl
    | some x => exact cvOf_erase tb g x


theorem ctlIn_erase (g : Game) (pl : Nat) : ctlIn (erase g) pl = ctlIn g pl := by
  simp only [ctlIn, erase, List.any_map]; rfl

theorem uOwnOf_erase (g : Game) (x : GO) : uOwnOf (erase g) (eraseO x) = uOwnOf g x := by
  unfold uOwnOf ctlEffs kwEffsOf kwPEffsOf
  simp only [ctlIn_erase]; rfl

theorem uOwn_erase (g : Game) (o : GO) : uOwn (erase g) (eraseO o) = uOwn g o := by
  unfold uOwn; rw [uOwnOf_erase]
  simp only [erase, List.filter_map, List.flatMap_map]
  congr 1; congr 1; funext x; exact congrArg (List.map _) (uOwnOf_erase g x)

theorem levelAbilityLines_erase (g : Game) : levelAbilityLines (erase g) = levelAbilityLines g := by
  have line (o : GO) (row : List Int) :
      levelAbilityLine (erase g) (eraseO o) row = levelAbilityLine g o row := by
    have name : (l1 (erase g) (eraseO o).p).name = (l1 g o.p).name :=
      congrArg (·.name) (l1_erase g o.p)
    unfold levelAbilityLine
    split <;> first | (rw [name]; rfl) | rfl
  unfold levelAbilityLines
  rw [show (erase g).ext levelGrantTag = g.ext levelGrantTag by rfl]
  split
  · rfl
  · simp only [erase, List.flatMap_map]
    congr 1
    funext o
    congr 1
    funext row
    exact line o row

theorem stationOffBattlefield_erase (g : Game) (o : GO) :
    stationOffBattlefield (erase g) (eraseO o) = stationOffBattlefield g o := by
  unfold stationOffBattlefield l1k
  rw [erG_erase]
  rfl

theorem stationTypeRows_erase (g : Game) : stationTypeRows (erase g) = stationTypeRows g := by
  have forms : stationForms (erase g) = stationForms g := rfl
  unfold stationTypeRows
  rw [forms]
  cases registered : stationForms g with
  | nil => rfl
  | cons form rest =>
    change (g.objs.map eraseO).filterMap (stationTypeRow (form :: rest) (erase g)) =
      g.objs.filterMap (stationTypeRow (form :: rest) g)
    rw [List.filterMap_map]
    congr 1
    funext o
    have key : l1k (erase g) (eraseO o) = l1k g o := by
      unfold l1k; rw [erG_erase]; rfl
    simp only [Function.comp_def, stationTypeRow, stationFormFor, key]
    rfl

theorem uRows_erase (g : Game) : uRows (erase g) = uRows g := by
  unfold uRows rowsT uC uN uP uA uX
  simp only [ctlIn_erase, abilityLines, levelAbilityLines_erase, stationTypeRows_erase]; rfl

/-- THEOREM (item 1 closed, round 4): the one pass on the P/T-erased game IS the pass on the game: the layer pass
reads no power / toughness record, with no hypothesis -/
theorem uNow_erase (tb : Nat → TyV) (g : Game) (o : GO) : uNow tb (erase g) (eraseO o) = uNow tb g o := by
  unfold uNow; rw [objIds_erase, uBase_erase, uOwn_erase, uRows_erase]

/-- THEOREM (one pass, every reader, no hypothesis): the P/T the loop writes is the P/T projection of the SAME pass
whose other projections are the controller, text, types, colour, keywords and ability instances the loop reads
(a creature after layer 4 of that pass; otherwise none, 208.3) -/
theorem ptA_onePass (base ptab) (g : Game) (o : GO)
    (hasPT : stationOffBattlefield g o = false)
    (hc : ((uPT (objIds g) (pRows ptab (erase g)) (pBase base (erase g) (uNow g.tbase g o))) o.p.id).1.ty.cre = true) :
    ptA base ptab g o = (((uPT (objIds g) (pRows ptab (erase g))
      (pBase base (erase g) (uNow g.tbase g o))) o.p.id).2.pt.1.toNat,
      ((uPT (objIds g) (pRows ptab (erase g))
      (pBase base (erase g) (uNow g.tbase g o))) o.p.id).2.pt.2) := by
  unfold ptA uAll; rw [uNow_erase, objIds_erase, stationOffBattlefield_erase]; simp [hc, hasPT]

private def stationLayerExample (zone : Zone) (charge : List Nat) : Game × GO :=
  let card : GO := { zone, p :=
    { id := 0, ctrl := 0, name := 22, tough := 0, damage := 0, dt := false,
      legend := false, creatureOrBattle := false, ctrs := charge, ctype := 2 ^ SB.CT.artifact } }
  let game : Game :=
    { objs := [card], fresh := 1, pls := []
      tbase := fun _ => ⟨2 ^ SB.CT.artifact, false, []⟩ }
  (withStationForms game [⟨22, 8, 2, 4, 5⟩], card)

theorem station_type_and_pt_threshold :
    let below := stationLayerExample .battlefield [8, 9]
    let reached := stationLayerExample .battlefield [8, 8]
    let inHand := stationLayerExample .hand [8, 8]
    let print : TS := ⟨⟨2 ^ SB.CT.artifact, false, []⟩, true, false⟩
    (stationTypeRows below.1).isEmpty = true ∧
      (stationTypeRows reached.1).map (fun row => (row.ap print).ty.ctype) =
        [2 ^ SB.CT.artifact ||| 2 ^ SB.CT.creature] ∧
      (stationPowerRows reached.1).map (fun row => row.f (fun _ => (cv0, ⟨(0, 0), []⟩)) (0, 0)) =
        [(4, 5)] ∧
      ptA (fun _ => (4, 5)) (fun _ => []) inHand.1 inHand.2 = (0, 0) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#guard
  let reached := stationLayerExample .battlefield [8, 8]
  let types := (uNow reached.1.tbase reached.1 reached.2 0).ty
  types.cre && types.ctype.testBit SB.CT.artifact &&
    ptA (fun _ => (0, 0)) (fun _ => []) reached.1 reached.2 == (4, 5)

theorem station_off_battlefield_no_pt (base ptab) (g : Game) (o : GO)
    (off : stationOffBattlefield g o = true) : ptA base ptab g o = (0, 0) := by
  simp [ptA, stationOffBattlefield_erase, off]

/-- THEOREM (208.3, 301.7a on the loop's P/T reader): a permanent that the one pass does not make a creature has no
power or toughness, whatever is printed on it -/
theorem ptA_noncreature (base ptab) (g : Game) (o : GO) (hb : onBf o = true)
    (hc : ((uPT (objIds g) (pRows ptab (erase g)) (pBase base (erase g) (uNow g.tbase g o))) o.p.id).1.ty.cre = false) :
    ptA base ptab g o = (0, 0) := by
  unfold ptA uAll; rw [uNow_erase, objIds_erase]; simp [hb, hc]


/-- THEOREM (613.6 on the pass): a part of a multi-sublayer ability that reads the lock applies, in its sublayer,
to EXACTLY the objects its group's first part applied to (stamped on them), and exists as long as any object
carries the stamp, even if the ability itself has been removed in the meantime -/
theorem lock_part (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat) (a : PAb) (m : M PV)
    (hl : a.fromLock = true) (hs : a.self = false) (i : Nat) :
    (abRow ptab ids g j nm k a).alive m = ids.any (fun x => (m x).2.lk.contains (j, nm, a.grp)) ∧
    (abRow ptab ids g j nm k a).hits m i = (m i).2.lk.contains (j, nm, a.grp) := by
  simp [abRow, PRow.hits, hl, hs]

/-- THEOREM (613.6 on the pass): the stamping part records its group on every object it applies to -/
theorem stamp_records (ptab : Nat → List PAb) (ids : List Nat) (g : Game) (j nm k : Nat) (a : PAb) (m : M PV)
    (hs : a.stamp = true) (i : Nat) (hh : (abRow ptab ids g j nm k a).alive m && (abRow ptab ids g j nm k a).hits m i) :
    (j, nm, a.grp) ∈ ((abRow ptab ids g j nm k a).g m i).2.lk := by
  unfold PRow.g; rw [if_pos hh]; simp [abRow, hs]

/-- THEOREM (613.8a "what it does", on the pass): a row whose change of some object's P/T depends on the current
map DEPENDS on an effect that changes that map's value read by it (e.g. "+1/+1 for each creature" on an effect
that changes the count), even when existence and affected set are unchanged -/
theorem dep_what (ids : List Nat) (rs : List PRow) (m : M PV) (e o : CEff (M PV)) (r : PRow)
    (he : pRowOf rs e = some r) (i : Nat) (hi : i ∈ ids) (hd : r.f m (m i).2.pt ≠ r.f (o.f m) (m i).2.pt) :
    depP ids rs m e o = true := by
  simp only [depP, he]
  have : (ids.any fun i => r.f m (m i).2.pt != r.f (o.f m) (m i).2.pt) = true :=
    List.any_eq_true.2 ⟨i, hi, by simpa using hd⟩
  simp [this]


/-- THEOREM (302.4c on the pass): layer 7 starts from the numbers printed on the card (for an object that is not a
copy and not face down), then the P/T rows of the pass apply -/
theorem printed_start (base : Nat → Int × Int) (g : Game) (v : M CV) (o : GO)
    (hf : g.objs.find? (·.p.id == o.p.id) = some o) (h : l1Hit g o.p.id = false) (hk : o.p.pk = none)
    (hc : o.p.cpt = none) : (pBase base g v o.p.id).2.pt = base o.p.id := by
  simp only [pBase]; exact ptB_plain base g o hf h hk hc

theorem uAll_start (tb base ptab) (g : Game) (o : GO) :
    uAll tb base ptab g o = uPT (objIds g) (pRows ptab g) (pBase base g (uNow tb g o)) := rfl

end CR.UNowPT

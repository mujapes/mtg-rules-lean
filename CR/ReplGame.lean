import CR.ReplOne
import CR.GameValidP3
import CR.CovW1_K11
import CR.Phasing
/-!
# Core item 2: the replacement rows live ON THE GAME, every effect event goes through `repl` (614-616)

* Rows are first-order DATA in the game's extension store, tag `rTag` (= 70): one `List Int` row per
  replacement / prevention effect in force: [src, self, pat, a, b, c, act, x, y, fin, once]
  (`RRow`); decoded to `Rep REv` by `rowRep`, a function defined after Prim and Game: no cycle.
* Rules-defined replacements are rows of the same list, read off the objects: 701.19a regeneration
  shields (GO.rgn) and 122.1c shield counters (`derived`).
* 616.1: the tier of a row is the RULE's (616.1a self-replacement 614.15 = data flag `self`; 616.1b
  control-on-entry act 9; everything else 616.1e); the affected player picks among the lowest tier
  through the loop's player-choice input Game.picks, with separate keys for a draw count and a first draw.
* `evT`: one event of an effect: read the event off the game, run `repl` on the game's rows, write back
  the rows that applied (615.6/615.7 amount shields shrink, one-shot rows go: `wbF`), then do what
  came out (none = the event does not happen: 614.17, 615, 614.10). Built from `EffI.look` (read the
  outcome code from the game) and `EffI.book`, so every invariant proved for all effects holds.
* `replT`: an effect with every event-producing instruction wrapped by `evT` (prims one by one,
  draws, moves incl. entering, leaves, destroy, sacrifice, tokens); the loop's effect table is
  `replT` of the old one (GameValidAllP4.effLoop).
-/
namespace CR.ReplGame
open CR CR.Gm CR.GameValid CR.ReplOne

/-! ## encoding of events as Nat lists (the outcome is read through EffI.look) -/
theorem zd_zc (z : Zone) : zd (zc z) = z := by cases z <;> rfl

def b2n (b : Bool) : Nat := if b then 1 else 0

def i2s (d : Int) : Nat := if d < 0 then 1 else 0
def si2 (s a : Nat) : Int := if s = 1 then -(a : Int) else (a : Int)

theorem si2_i2s (d : Int) : si2 (i2s d) d.natAbs = d := by
  unfold si2 i2s; split <;> split <;> omega

def encP : Prim → List Nat
  | .dmg t n => [0, t, n] | .dmgPl p n c => [1, p, n, b2n c] | .plus t n => [2, t, n] | .minus t n => [3, t, n]
  | .life p d => [4, p, i2s d, d.natAbs] | .poison p n => [5, p, n] | .ctr t k n => [6, t, k, n]
  | .unctr t k n => [7, t, k, n] | .loy t n => [8, t, n] | .heal t n => [9, t, n]

def decP : List Nat → Prim
  | [0, t, n] => .dmg t n | [1, p, n, c] => .dmgPl p n (c == 1) | [2, t, n] => .plus t n | [3, t, n] => .minus t n
  | [4, p, s, a] => .life p (si2 s a) | [5, p, n] => .poison p n | [6, t, k, n] => .ctr t k n
  | [7, t, k, n] => .unctr t k n | [8, t, n] => .loy t n | [9, t, n] => .heal t n
  | _ => .poison 0 0

theorem decP_encP (q : Prim) : decP (encP q) = q := by
  cases q with
  | dmgPl p n c => cases c <;> rfl
  | life p d => simp only [encP, decP, si2_i2s]
  | _ => rfl

def enc : REv → List Nat
  | .prim s q => 0 :: s :: encP q
  | .draw p => [1, p]
  | .move i fr to m => [2, i, zc fr, zc to, b2n m.tap, m.p1, m.ctl, m.cp, b2n m.back]
  | .destroy i => [3, i]
  | .create p n => [4, p, n]
  | .skip p st => [5, p, st]
  | .act i k => [6, i, k]
  | .tap i on => [7, i, b2n on]
  | .attach a t pl => [8, a, t, b2n pl]
  | .lose p => [9, p]
  | .drawBatch p n => [10, p, n]

def dec : List Nat → Option REv
  | 0 :: s :: r => some (.prim s (decP r))
  | [1, p] => some (.draw p)
  | [2, i, f, t, tp, p1, c, cp, bk] => some (.move i (zd f) (zd t) ⟨tp == 1, p1, c, cp, bk == 1⟩)
  | [3, i] => some (.destroy i)
  | [4, p, n] => some (.create p n)
  | [5, p, st] => some (.skip p st)
  | [6, i, k] => some (.act i k)
  | [7, i, o] => some (.tap i (o == 1))
  | [8, a, t, pl] => some (.attach a t (pl == 1))
  | [9, p] => some (.lose p)
  | [10, p, n] => some (.drawBatch p n)
  | _ => none

theorem dec_enc (e : REv) : dec (enc e) = some e := by
  cases e with
  | prim s q => simp only [enc, dec, decP_encP]
  | move i fr to m => cases m with | mk tp p1 c cp bk => cases tp <;> cases bk <;> simp [enc, dec, zd_zc, b2n]
  | tap i on => cases on <;> rfl
  | attach a t pl => cases pl <;> rfl
  | _ => rfl

theorem enc_inj {e e' : REv} (h : enc e = enc e') : e = e' := by
  have := dec_enc e; rw [h, dec_enc] at this; exact (Option.some.inj this).symm

/-- read a whole Nat list off the game, one `look` per entry -/
def lookN (r : Game → List Nat) : Nat → Nat → List Nat → (List Nat → EffI) → EffI
  | 0, _, acc, k => k acc.reverse
  | m + 1, i, acc, k => .look (fun g => (r g).getD i 0) (fun v => lookN r m (i + 1) (v :: acc) k)

def lookL (r : Game → List Nat) (k : List Nat → EffI) : EffI :=
  .look (fun g => (r g).length) (fun n => lookN r n 0 [] k)

theorem lookN_run (r : Game → List Nat) (k : List Nat → EffI) (g : Game) :
    ∀ (m i : Nat) (acc : List Nat), i + m = (r g).length →
      (lookN r m i acc k).run g = (k (acc.reverse ++ (r g).drop i)).run g := by
  intro m
  induction m with
  | zero => intro i acc h; simp only [lookN]; rw [List.drop_of_length_le (by omega), List.append_nil]
  | succ m ih =>
    intro i acc h
    simp only [lookN, EffI.run]
    rw [ih (i + 1) _ (by omega)]
    have hi : i < (r g).length := by omega
    have hd : (r g).drop i = (r g).getD i 0 :: (r g).drop (i + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.drop_eq_getElem_cons hi
    rw [hd]; simp

theorem lookL_run (r : Game → List Nat) (k : List Nat → EffI) (g : Game) :
    (lookL r k).run g = (k (r g)).run g := by
  simp only [lookL, EffI.run]; rw [lookN_run r k g _ 0 [] (by omega)]; simp

/-! ## the rows -/

theorem wbG_book (tr : List (Nat × Nat × Nat)) : BookOnly (wbG tr) := by
  intro g; unfold wbG; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩


/-! ## one event of an effect -/

/-- 615.13 (R8): the Event.ext tag of "damage was prevented" -/
def prevTag : Nat := 89

/-- A resolving damage instruction can read prevention attempts from
its trace even when the damage itself cannot be prevented. -/
def preventionAttemptTag : Nat := 206

def countPreventionAttempts (g : Game) : Bool :=
  !(g.ext preventionAttemptTag).isEmpty

def damageRow (g : Game) (tag : Nat) (row : RRow) : Rep REv :=
  let ordinary := rowRep g tag row
  if countPreventionAttempts g then
    let attempt := fun e => prevK row e && noPrev g e
    { ordinary with
      applies := fun e => ordinary.applies e || (attempt e && alive g row && pmatchG g row e &&
        redirOK g row e && preventionInRange g row e)
      rewrite := fun e => if attempt e then some e else ordinary.rewrite e }
  else ordinary

def absorbBit : Nat := 32

def absorbAmounts (g : Game) (o : GO) : List Nat :=
  ((kwP6 g o).filter (·.1 == absorbBit)).map (·.2)

def absorbRow (g : Game) (tag target amount : Nat) : Rep REv :=
  damageRow g tag
    { src := (target : Int), self := false, pat := 0, a := (target : Int)
      b := -1, c := -1, act := 1, x := (amount : Int), y := 0, fin := -1, once := false }

def absorbRows (g : Game) : List (Rep REv) :=
  let base := g.objs.foldl (fun maxId o => max maxId (o.p.id + 1)) 0
  let instances := (g.objs.filter onBf).flatMap fun o => (absorbAmounts g o).map (o.p.id, ·)
  instances.zipIdx.map fun ((target, amount), index) =>
    absorbRow g (3 * (base + index) + 1) target amount

/-- 615.13: a stored row that is a prevention effect on this event (act 1 prevent up to x, act 0 on damage) -/
def prevRowAt (g : Game) (e : REv) (tag : Nat) : Bool :=
  if tag % 3 == 0 then (((g.ext rTag)[tag / 3]?).bind parse).any (fun r => prevK r e)
  else isDmg e && (absorbRows g).any (·.tag == tag)

/-- the event's [source, 0 object / 1 player, target] -/
def prevWhat : REv → List Int
  | .prim s (.dmg t _) => [(s : Int), 0, (t : Int)]
  | .prim s (.dmgPl p _ _) => [(s : Int), 1, (p : Int)]
  | _ => []

/-- 615.13: one "damage was prevented" event per prevention effect (stored row) that was applied to the event
and prevented some or all of its damage: Event.ext prevTag [source, kind, target, row tag, amount prevented] -/
def prevEvs (g : Game) (e : REv) (tr : List (Nat × Nat × Nat)) : List Event :=
  (tr.filter (fun t => prevRowAt g e t.1 && decide (t.2.2 < t.2.1))).map
    (fun t => .ext prevTag (prevWhat e ++ [(t.1 : Int), ((t.2.1 - t.2.2 : Nat) : Int)]))

/-- 615.13: log the prevention events (prevention triggers match them) -/
def prevLog (g0 : Game) (e : REv) (tr : List (Nat × Nat × Nat)) (g : Game) : Game :=
  if prevEvs g0 e tr = [] then g else { g with evs := g.evs ++ prevEvs g0 e tr }

theorem prevLog_book (g0 : Game) (e : REv) (tr : List (Nat × Nat × Nat)) : BookOnly (prevLog g0 e tr) := by
  intro g; unfold prevLog; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

theorem prevEvs_nil (g : Game) (e : REv) : prevEvs g e [] = [] := rfl

/-- the write-back of event `ev` (read from the game before it changes), and the 615.13 prevention event -/
def wbF (ev : Game → Option REv) (g : Game) : Game :=
  match ev g with
  | none => g
  | some e => prevLog g e (traceG g e) (wbG (traceG g e) g)

@[simp] theorem wbF_fresh (ev : Game → Option REv) (g : Game) :
    (wbF ev g).fresh = g.fresh := by
  unfold wbF
  split
  · rfl
  · unfold prevLog wbG
    split <;> (split <;> rfl)

theorem wbF_book (ev : Game → Option REv) : BookOnly (wbF ev) := by
  intro g; unfold wbF; split
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · rename_i e _
    have h1 := prevLog_book g e (traceG g e) (wbG (traceG g e) g)
    have h2 := wbG_book (traceG g e) g
    exact ⟨h1.1.trans h2.1, Nat.le_trans h2.2.1 h1.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

/-- the outcome code: 0 no event (the instruction does nothing), 1 replaced by nothing, 3 unchanged,
2 :: enc e' replaced by e' -/
def code (ev : Game → Option REv) (g : Game) : List Nat :=
  match ev g with
  | none => [0]
  | some e => match replG g e with
    | none => [1]
    | some e' => if enc e' = enc e then [3] else 2 :: enc e'

/-- 614.1/614.6: one event of an effect through the one step; `orig` = the instruction as written,
`dk` = what an outcome does -/
def evT (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI) : EffI :=
  lookL (code ev) fun c => match c with
    | [1] => .book (wbF ev) (wbF_book ev)
    | [3] => .seq (.book (wbF ev) (wbF_book ev)) orig
    | 2 :: r => match dec r with
      | some e' => .seq (.book (wbF ev) (wbF_book ev)) (dk e')
      | none => orig
    | _ => orig

/-- THEOREM (the one step's semantics): the event read off the game goes through `repl` on the game's rows;
the rows that applied write back; then nothing happens (none), the instruction as written (unchanged), or
the replaced event -/
theorem evT_run (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI) (g : Game) :
    (evT ev dk orig).run g =
      match ev g with
      | none => orig.run g
      | some e => match replG g e with
        | none => wbF ev g
        | some e' => if enc e' = enc e then orig.run (wbF ev g) else (dk e').run (wbF ev g) := by
  unfold evT; rw [lookL_run]
  unfold code
  cases hv : ev g with
  | none => rfl
  | some e =>
    simp only
    cases hr : replG g e with
    | none => rfl
    | some e' =>
      simp only
      by_cases h : enc e' = enc e
      · simp only [h, ite_true]; rfl
      · simp only [h, ite_false, dec_enc]; rfl

/-- the trace is empty when no row applies -/
theorem traceF_none (pick) (n : Nat) (rs : List (Rep REv)) (e : REv) (h : cands rs e = []) : traceF pick n rs e = [] := by
  cases n with
  | zero => rfl
  | succ n => simp [traceF, h]

theorem cands_nil (rs : List (Rep REv)) (e : REv) (h : ∀ r ∈ rs, r.applies e = false) : cands rs e = [] := by
  unfold cands; simp only
  have : rs.filter (·.applies e) = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
  simp [this]

/-- THEOREM (614.1 bridge): when no row of the game applies to the event, the instruction runs exactly as
written (the game is untouched by the step) -/
theorem evT_none (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI) (g : Game)
    (h : ∀ e, ev g = some e → ∀ r ∈ rows g, r.applies e = false)
    (intrinsic : ∀ e, ev g = some e → attractionInactive g e = true) :
    (evT ev dk orig).run g = orig.run g := by
  rw [evT_run]
  cases hv : ev g with
  | none => rfl
  | some e =>
    obtain ⟨ordinary, trace⟩ := idleReplacements g e (h e hv) (intrinsic e hv)
    have written : wbF ev g = g := by
      unfold wbF
      rw [hv]
      simp [trace, wbG, prevLog, prevEvs_nil]
    simp [ordinary, written]

/-! ## what an outcome does -/

/-- 701.19a–b / 122.1c: the replacement's own result on a permanent. -/
def actF (i k : Nat) (g : Game) (x : GO) : GO :=
  if x.p.id == i && onBf x then
    if k = 0 then dRep g.cleanups x else if k = 3 then regenStatic x else shF x
  else x

theorem actF_kept (i k : Nat) (g : Game) : Kept (actF i k g) := by
  intro o; unfold actF; split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 701.19b: the static ability supplies a continuing destruction
replacement while its source is on the battlefield. -/
def staticRegenerationRow (source target : Nat) : List Int :=
  [(source : Int), 0, 7, (target : Int), -1, -1, 5, 0, 0, -1, 0]

theorem staticRegenerationRow_outcome (g : Game) (i source target : Nat) :
    ((parse (staticRegenerationRow source target)).map (fun r => (rowRep g i r).rewrite (.destroy target))) =
      some (some (.act target 3)) := rfl

theorem staticRegeneration_preserves_shields (i : Nat) (g : Game) (o : GO)
    (target : o.p.id = i) (field : onBf o = true) :
    let saved := actF i 3 g o
    saved.rgn = o.rgn ∧ saved.p.ctrs = o.p.ctrs ∧
      saved.p.damage = 0 ∧ saved.p.dt = false ∧ saved.p.tapped = true := by
  simp [actF, regenStatic, target, field]

/-- 615.9: a resolved effect shields the recipient against a selected
source. Card data supplies the chosen source and the required type and color
masks. A finite shield retains its remaining amount for later events. -/
def chosenDamageShield (recipient : Tgt) (source requiredTypes requiredColors : Nat)
    (amount : Option Nat) (thisTurn : Bool) (controller : Option Nat := none) : EffI :=
  .book (fun g =>
    let pattern : Int := match recipient with | .obj _ => 17 | .pl _ => 18
    let target := match recipient with | .obj id => id | .pl player => player
    let quality := requiredTypes * 256 + requiredColors % 256
    let action : Int := if amount.isSome then 1 else 0
    let expiry : Int := if thisTurn then (g.cleanups : Int) else -1
    let row : List Int := [-1, 0, pattern, (target : Int), (source : Int), (quality : Int),
      action, (amount.getD 0 : Int), 0, expiry, 0] ++ controller.toList.map Int.ofNat
    let eligible := amount != some 0 && (parse row).any (fun r => chosenShieldSource g r source)
    { g with ext := fun tag => if tag == rTag && eligible then g.ext tag ++ [row] else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem id_book : BookOnly (fun g => g) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 614.1c / 614.12: the entering object (new id `nid`) gets what its entry replacements said: tapped (no tap
event: it ENTERS tapped), +1/+1 counters put on it as it enters (122.6), control (110.2; a seat only) -/
def tapF (nid : Nat) (_ : Game) (x : GO) : GO := if x.p.id == nid && onBf x then { x with p := { x.p with tapped := true } } else x

theorem tapF_kept (nid : Nat) (g : Game) : Kept (tapF nid g) := by
  intro o; unfold tapF; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 616.1b / 110.2 / 613.1b: "enters under player pl's control" as a layer-2 row of the game's layer store
(Game.lsTag rank 2: [obj, 2, md, pl, ts, end, cda, src, need]) with the entering object's timestamp; the pass
gives control only to a player still in the game (lsRowC / uC: ctlIn) -/
def ctlRow (nid pl : Nat) (g : Game) : Game :=
  { g with ext := fun s => if s = lsTag then g.ext lsTag ++ [[(nid : Int), 2, 0, (pl : Int), (nid : Int), -1, 0, (nid : Int), -1]] else g.ext s }

theorem ctlRow_book (nid pl : Nat) : BookOnly (ctlRow nid pl) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 616.1d / 712.8 (R8): the entering object's back face is up (Game.tback, turned over 0 times) -/
def backF (nid : Nat) (g : Game) : Game := { g with tback := (nid, 0) :: g.tback }

theorem backF_book (nid : Nat) : BookOnly (backF nid) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 616.1c / 707.2 (R8): the entering object becomes a copy of object src (all its copiable values) -/
def copyF (nid src : Nat) : EffI := .gen (CovW1_K11.cpH nid src (fun s _ => s)) (fun g => g) (CovW1_K11.cpH_kept nid src _) id_book

/-- R8: the entry modifications of 616.1c (copy) and 616.1d (back face up) -/
def entX (m : EntM) (nid : Nat) : EffI :=
  .seq (if 0 < m.cp then copyF nid (m.cp - 1) else .book (fun g => g) id_book)
    (if m.back then .book (backF nid) (backF_book nid) else .book (fun g => g) id_book)

def entE (m : EntM) (nid : Nat) : EffI :=
  .seq (if m.tap then .gen (tapF nid) (fun g => g) (tapF_kept nid) id_book else .book (fun g => g) id_book)
    (.seq (.prims nid [.plus nid m.p1])
      (.seq (if 0 < m.ctl then .book (ctlRow nid (m.ctl - 1)) (ctlRow_book nid (m.ctl - 1)) else .book (fun g => g) id_book)
        (entX m nid)))

/-- Only regeneration outcomes remove a creature from combat. A shield
counter can replace the same destruction without regenerating it. -/
def actBook (i k : Nat) (g : Game) : Game :=
  if (findBf g i).any (fun o => k == 3 || (k == 0 && regAlive g.cleanups o)) then
    { g with ext := fun tag =>
        if tag = regeneratedTag then g.ext tag ++ [[(i : Int)]] else g.ext tag }
  else g

theorem actBook_only (i k : Nat) : BookOnly (actBook i k) := fun g => by
  unfold actBook
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

@[simp] theorem actBook_fcast (i k : Nat) (g : Game) : (actBook i k g).fcast = g.fcast := by
  unfold actBook
  split <;> rfl

/-- R8: no entry modification at all -/
def _root_.CR.ReplOne.EntM.plain (m : EntM) : Prop := m.tap = false ∧ m.p1 = 0 ∧ m.ctl = 0 ∧ m.cp = 0 ∧ m.back = false

instance (m : EntM) : Decidable m.plain := by unfold EntM.plain; exact inferInstance

/-- n copies of an instruction -/
def rep (e : EffI) : Nat → EffI
  | 0 => .book (fun g => g) id_book
  | n + 1 => .seq e (rep e n)

/-- the general outcome decoder (moves and tokens get theirs from the instruction) -/
def dkG (mk : Nat → Zone → EffI) (tok : Nat → EffI) : REv → EffI
  | .prim s q => .primsK s [q]   -- R8 core item 5: the keyword-aware damage path
  | .draw p => .draw p
  | .drawBatch p n => rep (.draw p) n
  | .move i _ to m => if m.plain then mk i to else .bind (mk i to) (entE m)
  | .destroy i => .destroy i
  | .create _ n => tok n
  | .skip _ _ => .book (fun g => g) id_book
  | .act i k => .gen (actF i k) (actBook i k) (actF_kept i k) (actBook_only i k)
  | .tap i on => .tap i on
  | .attach a t pl => if pl then .attachP a t else .attach a t
  | .lose p => .lose (fun _ => [p])

def drawBatchCount (player requested : Nat) (g : Game) : Nat :=
  match replG g (.drawBatch player requested) with
  | some (.drawBatch _ count) => count
  | _ => 0

/-- 121.2a: replace the instruction's count and write back the effects
that applied before the individual draw instructions begin. -/
def drawBatchE (player requested : Nat) : EffI :=
  if requested < 2 then rep (.draw player) requested
  else .look (drawBatchCount player requested) fun count =>
    .seq (.book (fun g => wbG (traceG g (.drawBatch player requested)) g)
      (fun g => wbG_book _ g)) (rep (.draw player) count)

/-! ## the events of the instructions -/

def zoneOf (g : Game) (i : Nat) : Option Zone := (g.objs.find? (·.p.id == i)).map (·.zone)

def evMove (t : Nat) (z : Zone) (g : Game) : Option REv := (zoneOf g t).map fun fr => .move t fr z {}

def evFirst (q : GO → Bool) (z : Zone) (g : Game) : Option REv :=
  (g.objs.find? (fun o => o.zone != .stack && (nbfx z o && q o))).map fun o => .move o.p.id o.zone z {}

/-- R8 (104.3 / 614.17): the write-back of the loss events the rows replaced by nothing (one-shot "can't
lose" rows are used up), one after the other -/
def loseWb (S : List Nat) (g : Game) : Game := S.foldl (fun h p => wbG (traceG h (.lose p)) h) g

theorem loseWb_book : ∀ (S : List Nat), BookOnly (loseWb S)
  | [], _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | p :: S, g => by
    have h1 := wbG_book (traceG g (.lose p)) g
    have h2 := loseWb_book S (wbG (traceG g (.lose p)) g)
    exact ⟨h2.1.trans h1.1, Nat.le_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- R8: the players whose loss the one step replaces by nothing -/
def saved (who : Game → List Nat) (g : Game) : List Nat := (who g).filter fun p => (replG g (.lose p)).isNone

/-- R8 (104.3 as an event): read the saved players, write back their rows, then the others lose -/
def loseT (who : Game → List Nat) : EffI :=
  lookL (saved who) fun S => .seq (.book (loseWb S) (loseWb_book S)) (.lose fun g => (who g).filter fun p => p ∉ S)

def tokenCreationTag : Nat := 133

/-- A creation filter names a replacement source and the required printed
type and color masks. Disabled rows keep their original positions so that
replacement write-back still identifies the same stored rows. -/
def tokenCreationView (g : Game) (p : SB.Perm) : Game :=
  if (g.ext tokenCreationTag).isEmpty then g else
    { g with ext := fun tag =>
      if tag = rTag then
        (g.ext tag).map (fun raw => match parse raw with
          | some row =>
            if row.pat != 8 || (g.ext tokenCreationTag).all (fun guard => match guard with
              | [source, types, colors] => source != row.src ||
                  (p.ctype &&& types.toNat) == types.toNat && (p.color &&& colors.toNat) == colors.toNat
              | _ => true) then raw else []
          | none => raw)
      else g.ext tag }

def creationOwnerLeft (g : Game) (owner : Nat) : Bool :=
  (g.pls[owner]?).any (·.lost)

def tokenReplacementCount (p : SB.Perm) (g : Game) : Nat :=
  if creationOwnerLeft g p.ctrl then 0 else
    match replG (tokenCreationView g p) (.create p.ctrl 1) with
    | some (.create _ n) => n
    | _ => 0

def tokenCreationWriteBack (p : SB.Perm) (g : Game) : Game :=
  if creationOwnerLeft g p.ctrl then g else
    wbG (traceG (tokenCreationView g p) (.create p.ctrl 1)) g

theorem tokenCreationWriteBack_book (p : SB.Perm) : BookOnly (tokenCreationWriteBack p) := by
  intro g
  unfold tokenCreationWriteBack
  split
  · exact id_book g
  · exact wbG_book _ g

/-- A Commander game has a format row. Additional rows authorize one
particular outside card for an effect that specifically imports it. -/
@[simp] def commanderOutsideTag : Nat := 192

def commanderFormatRows (g : Game) : List (List Int) :=
  (g.ext commanderOutsideTag).filter (· == [-1])

def markCommanderFormat (g : Game) : Game :=
  { g with ext := fun tag =>
    if tag = commanderOutsideTag then [[-1]] else g.ext tag }

def commanderOutsideAllowed (g : Game) (player : Nat) (card : GO) : Bool :=
  !(g.ext commanderOutsideTag).contains [-1] || card.p.nontrad ||
    (g.ext commanderOutsideTag).contains [(player : Int), (card.p.id : Int)]

private def outsideAuthorization (row : List Int) (add : Bool) (g : Game) : Game :=
  { g with ext := fun tag =>
    if tag = commanderOutsideTag then
      if add then row :: g.ext tag else (g.ext tag).erase row
    else g.ext tag }

def withCommanderOutsideAuthorization (player card : Nat) (effect : EffI) : EffI :=
  let row : List Int := [(player : Int), (card : Int)]
  let set (add : Bool) : EffI := .book (outsideAuthorization row add)
    (fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩)
  .seq (set true) (.seq effect (set false))

private def authorizedOutsideCard (player : Nat) (query : GO → Bool) (dest : Zone)
    (g : Game) : Option GO :=
  if creationOwnerLeft g player then none else
    (pickOut player (fun card => nbf dest card && query card && commanderOutsideAllowed g player card &&
      dungeonOutsideAllowed g player dest card)
      g.outside).map Prod.fst

def replFromOut (player : Nat) (query : GO → Bool) (dest : Zone) : EffI :=
  .look (fun g => ((authorizedOutsideCard player query dest g).map (fun card => card.p.id + 1)).getD 0) fun
  | 0 => .prims 0 []
  | id + 1 =>
    .look (fun g => if (authorizedOutsideCard player query dest g).any (·.p.nontrad) then 1 else 0) fun nontraditional =>
      let selected := fun (card : GO) => query card && card.p.id == id && card.p.nontrad == (nontraditional == 1)
      evT (fun g => (pickOut player (fun card => nbf dest card && selected card && dungeonOutsideAllowed g player dest card) g.outside).map fun row =>
        .move row.1.p.id .outside dest {})
        (dkG (fun i zone => .fromOut player (fun card => selected card && card.p.id == i) zone)
          (fun _ => .fromOut player selected dest)) (.fromOut player selected dest)

theorem departed_owner_no_outside_entry (player : Nat) (query : GO → Bool) (dest : Zone) (g : Game)
    (departed : creationOwnerLeft g player = true) : (replFromOut player query dest).run g = g := by
  simp [replFromOut, authorizedOutsideCard, departed, EffI.run, runPrims]

/-- The creation stage reads the fixed template before any continuous
effects. Each surviving token then goes through its entry stage. -/
def replToken (p : SB.Perm) : EffI :=
  .look (tokenReplacementCount p) fun count =>
    .seq (.book (tokenCreationWriteBack p) (tokenCreationWriteBack_book p)) (rep (.token p) count)

/-- Effect damage considers absorb in the same ordering decision as
stored prevention and redirection, including redirection to another recipient. -/
def effectDamageRows (g : Game) : List (Rep REv) :=
  let storedRows := (g.ext rTag).zipIdx.filterMap fun (data, index) =>
    (parse data).map (damageRow g (3 * index))
  storedRows ++ derived g ++ absorbRows g

/-- Zero-amount prevention attempts remain in the observed trace but
cannot spend or remove a prevention shield. -/
def damageWritebackTrace (g : Game) (event : REv) (trace : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) :=
  if countPreventionAttempts g then
    trace.filter fun (tag, before, after) => !prevRowAt g event tag || before != after
  else trace

theorem damageWritebackTrace_preserves_shield (g : Game) (event : REv)
    (trace : List (Nat × Nat × Nat)) (tag amount : Nat)
    (counting : countPreventionAttempts g = true) (prevention : prevRowAt g event tag = true) :
    (tag, amount, amount) ∉ damageWritebackTrace g event trace := by
  simp [damageWritebackTrace, counting, prevention]

def effectDamageWriteBack (event : REv) (g : Game) : Game :=
  let candidates := effectDamageRows g
  let trace := traceF (pickG g) candidates.length candidates event
  prevLog g event trace (wbG (damageWritebackTrace g event trace) g)

theorem effectDamageWriteBack_book (event : REv) : BookOnly (effectDamageWriteBack event) := by
  intro g
  unfold effectDamageWriteBack
  dsimp only
  let candidates := effectDamageRows g
  let trace := traceF (pickG g) candidates.length candidates event
  let writes := damageWritebackTrace g event trace
  have log := prevLog_book g event trace (wbG writes g)
  have store := wbG_book writes g
  exact ⟨log.1.trans store.1, Nat.le_trans store.2.1 log.2.1,
    log.2.2.1.trans store.2.2.1, log.2.2.2.1.trans store.2.2.2.1, log.2.2.2.2.trans store.2.2.2.2⟩

def decodePrimitive (source : Nat) : REv → EffI :=
  dkG (fun i z => .move i z) (fun _ => .prims source [])

def replacePrimitive (source : Nat) (q : Prim) : EffI :=
  let event := REv.prim source q
  if isDmg event then
    lookL (fun g => match (repl (pickG g) (effectDamageRows g) event).1 with
      | none => []
      | some outcome => enc outcome) fun result =>
      .seq (.book (effectDamageWriteBack event) (effectDamageWriteBack_book event))
        (match dec result with
        | none => .prims source []
        | some outcome => decodePrimitive source outcome)
  else evT (fun _ => some event) (decodePrimitive source) (.primsK source [q])

def exileReturnLinkTag : Nat := 205

/-- Record the exact identity of a card exiled until a particular
permanent leaves the battlefield. -/
def registerExileReturn (source exiled : Nat) : EffI :=
  .book (fun g =>
    let row := [Int.ofNat source, Int.ofNat exiled]
    if (g.ext exileReturnLinkTag).contains row then g
    else { g with ext := fun tag =>
      if tag = exileReturnLinkTag then g.ext tag ++ [row] else g.ext tag })
    (fun g => by
      dsimp only
      split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def battlefieldDeparture (source : Int) : Event → Bool
  | .zone old _ .battlefield dest => Int.ofNat old == source && dest != .battlefield
  | _ => false

private def exileReturnDue (events : List Event) : List Int → Bool
  | [source, _] => events.any (battlefieldDeparture source)
  | _ => false

def exileReturnTargets (cursor : Nat) (g : Game) : List Nat :=
  let events := g.evs.drop cursor
  if events.isEmpty then [] else
  ((g.ext exileReturnLinkTag).filterMap fun row =>
    match row with
    | [_, exiled] => if 0 ≤ exiled && exileReturnDue events row then some exiled.toNat else none
    | _ => none).eraseDups

theorem exileReturnTargets_departed (g : Game) (cursor source exiled new : Nat) (dest : Zone)
    (registered : [Int.ofNat source, Int.ofNat exiled] ∈ g.ext exileReturnLinkTag)
    (departed : Event.zone source new .battlefield dest ∈ g.evs.drop cursor)
    (otherZone : dest ≠ .battlefield) :
    exiled ∈ exileReturnTargets cursor g := by
  have nonempty : (g.evs.drop cursor).isEmpty = false := by
    cases h : g.evs.drop cursor with
    | nil => simp [h] at departed
    | cons event events => rfl
  simp only [exileReturnTargets, nonempty, Bool.false_eq_true, ite_false]
  apply List.mem_eraseDups.mpr
  apply List.mem_filterMap.mpr
  refine ⟨_, registered, ?_⟩
  have matched : (g.evs.drop cursor).any (battlefieldDeparture (Int.ofNat source)) = true :=
    List.any_eq_true.mpr ⟨_, departed, by simp [battlefieldDeparture, otherZone]⟩
  simp [exileReturnDue]
  exact List.any_eq_true.mp matched

def consumeExileReturns (cursor : Nat) : EffI :=
  .book (fun g =>
    let events := g.evs.drop cursor
    if events.isEmpty then g else { g with ext := fun tag =>
      if tag = exileReturnLinkTag then (g.ext tag).filter (!exileReturnDue events ·) else g.ext tag })
    (fun g => by
      dsimp only
      split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

def returnExiledCard (card : Nat) : EffI :=
  .look (fun g => if (objById g card).any (fun o => o.zone == .exile) then 1 else 0) fun present =>
    if present = 1 then evT (evMove card .battlefield)
      (dkG (fun id zone => .move id zone) (fun _ => .move card .battlefield)) (.move card .battlefield)
    else .prims 0 []

/-- Resolve the zone change and then the due one-shot returns, before the
surrounding effect continues. Each return uses the ordinary zone replacement path. -/
def withExileReturns (effect : EffI) : EffI :=
  .look (fun g => if (g.ext exileReturnLinkTag).isEmpty then 0 else g.evs.length + 1) fun
    | 0 => effect
    | cursor + 1 =>
      .seq effect (lookL (exileReturnTargets cursor) fun cards =>
        .seq (consumeExileReturns cursor)
          (cards.foldr (fun card next => .seq (returnExiledCard card) next) (.prims 0 [])))

theorem withExileReturns_idle (g : Game) (effect : EffI) (empty : g.ext exileReturnLinkTag = []) :
    (withExileReturns effect).run g = effect.run g := by
  simp [withExileReturns, empty, EffI.run]

theorem withExileReturns_noChange (g : Game) (effect : EffI) (same : effect.run g = g) :
    (withExileReturns effect).run g = g := by
  cases h : (g.ext exileReturnLinkTag).isEmpty
  · simp only [withExileReturns, EffI.run, h, Bool.false_eq_true, ite_false, same, lookL_run]
    simp [exileReturnTargets, exileReturnDue, consumeExileReturns, EffI.run, runPrims]
  · simp only [withExileReturns, EffI.run, h, ite_true]
    exact same

private def phaseReturnDueAfter (events : List Event) : List Int → Bool
  | [_target, source, _count] => events.any (battlefieldDeparture source)
  | _ => false

def phaseReturnTargets (cursor : Nat) (g : Game) : List Nat :=
  let events := g.evs.drop cursor
  if events.isEmpty then [] else
  ((g.ext phUntilTag).filterMap fun row =>
    match row with
    | [target, _, count] =>
      if 0 ≤ target && phaseReturnDueAfter events row && phaseUntilLinkActive g target.toNat count
      then some target.toNat else none
    | _ => none).eraseDups

def takePhaseReturns (cursor : Nat) : EffI :=
  .book (fun g =>
    let events := g.evs.drop cursor
    let targets := phaseReturnTargets cursor g
    if events.isEmpty then g else
      { g with
        phq := if targets.isEmpty then g.phq else g.phq ++ [(targets, false)]
        ext := fun tag => if tag = phUntilTag then
          (g.ext tag).filter (!phaseReturnDueAfter events ·) else g.ext tag })
    (fun g => by
      dsimp only
      split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- Source departures queue one request for every live phase return.
The common phasing boundary applies the batch and its attached objects. -/
def withPhaseReturns (effect : EffI) : EffI :=
  .look (fun g => if (g.ext phUntilTag).any (fun row => row.length == 3) then g.evs.length + 1 else 0)
    (fun
    | 0 => effect
    | cursor + 1 => .seq effect (takePhaseReturns cursor))

theorem withPhaseReturns_queues (effect : EffI) (g : Game)
    (registered : (g.ext phUntilTag).any (fun row => row.length == 3) = true)
    (nonempty : (phaseReturnTargets g.evs.length (effect.run g)).isEmpty = false) :
    ((withPhaseReturns effect).run g).phq =
      (effect.run g).phq ++ [(phaseReturnTargets g.evs.length (effect.run g), false)] := by
  have recent : ((effect.run g).evs.drop g.evs.length).isEmpty = false := by
    cases h : (effect.run g).evs.drop g.evs.length with
    | nil =>
      have empty : phaseReturnTargets g.evs.length (effect.run g) = [] := by
        simp [phaseReturnTargets, h, phaseReturnDueAfter]
      simp [empty] at nonempty
    | cons event events => rfl
  simp only [withPhaseReturns, EffI.run, registered, ite_true, takePhaseReturns, recent, nonempty,
    Bool.false_eq_true, ite_false]

theorem withPhaseReturns_noChange (g : Game) (effect : EffI) (same : effect.run g = g) :
    (withPhaseReturns effect).run g = g := by
  cases h : (g.ext phUntilTag).any (fun row => row.length == 3)
  · simp only [withPhaseReturns, EffI.run, h, Bool.false_eq_true, ite_false]
    exact same
  · simp only [withPhaseReturns, EffI.run, h, ite_true, same, takePhaseReturns,
      List.drop_length, List.isEmpty_nil]

def directControlLoss (g : Game) (target oldController : Nat) : List Event :=
  if (findBf g target).any (fun o => o.p.ctrl != oldController)
  then [.ctlLost target oldController] else []

/-- Record a successful control change at the instruction that made it.
This preserves separate changes to the same permanent within one effect. -/
def controlWithLossEvent (target player : Nat) : EffI :=
  .look (fun g => ((findBf g target).map (fun o => o.p.ctrl + 1)).getD 0) fun
    | 0 => .control target player
    | old + 1 =>
      .seq (.control target player)
        (.book (fun g => { g with evs := g.evs ++ directControlLoss g target old })
          (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

theorem controlWithLossEvent_evs (g : Game) (target player : Nat) (before : GO)
    (present : findBf g target = some before) :
    let changed := (EffI.control target player).run g
    ((controlWithLossEvent target player).run g).evs =
      changed.evs ++ directControlLoss changed target before.p.ctrl := by
  simp only [controlWithLossEvent, EffI.run, present, Option.map_some, Option.getD_some]

end CR.ReplGame

namespace CR.Mad
open CR.Gm

def madnessExiledEvent (card flag costKey : Nat) : Event :=
  .ext madnessExiledEventTag [Int.ofNat card, Int.ofNat flag, Int.ofNat costKey]

def madnessFlagsTag : Nat := 208

def registeredMadnessSlot (g : Game) (flag : Nat) : Option Nat :=
  (g.ext madnessFlagsTag).findSome? fun
    | [registered, index] =>
      if registered == Int.ofNat flag && 0 ≤ index &&
          (g.kwT[index.toNat]?).any (fun row => row.flag == flag && row.zone == .exile)
      then some index.toNat else none
    | _ => none

/-- A discard uses the affected player's choice only when several live
registered madness instances are available. The first is the default. -/
def madnessDiscardChoiceKey (card : Nat) : Nat := 2 ^ 61 + card

def madnessDiscardOptions (g : Game) (player card : Nat) : List (Nat × Nat) :=
  match findHand g player card with
  | none => []
  | some o => ((kwP6 g o).filter fun (flag, key) =>
      key < 1024 && (registeredMadnessSlot g flag).isSome).eraseDups

def recordMadnessExileAt (start original flag costKey : Nat) (g : Game) : Game :=
  { g with evs := match (g.evs.drop start).find? (fun event => match event with
      | .zone old _ .hand .exile => old == original
      | _ => false) with
    | some (.zone _ fresh .hand .exile) =>
      if (objById g fresh).any (fun o => o.zone == .exile)
      then g.evs ++ [madnessExiledEvent fresh flag costKey] else g.evs
    | _ => g.evs }

def chooseMadnessDiscard (g : Game) (player card : Nat) : Option (Nat × Nat) :=
  let options := madnessDiscardOptions g player card
  (options[g.picks (player, madnessDiscardChoiceKey card)]?).or options.head?

end CR.Mad

namespace CR.ReplGame
open CR.Gm CR.GameValid CR.ReplOne

def discardMadness (g : Game) (card : Nat) : Option (Nat × Nat) :=
  if (g.ext Mad.madnessFlagsTag).isEmpty then none
  else (objById g card).bind fun o => Mad.chooseMadnessDiscard g o.owner card

-- Stored rows use a multiple of three. Keep the temporary row outside
-- that range so write-back cannot consume an unrelated stored row.
private def madnessReplacementTag (normal : List (Rep REv)) : Nat :=
  3 * (normal.foldl (fun largest row => max largest row.tag) 0 + 1) + 1

private def discardRows (g : Game) (card : Nat) : List (Rep REv) :=
  let normal := rows g
  if (discardMadness g card).isSome then
    normal ++ [{
      tag := madnessReplacementTag normal
      tier := 5
      applies := fun event => match event with
        | .move i .hand .graveyard _ => i == card
        | _ => false
      rewrite := fun event => match event with
        | .move i .hand .graveyard mods => some (.move i .hand .exile mods)
        | _ => some event }]
  else normal

private def pickDiscard (g : Game) (card : Nat) (candidates : List (Rep REv)) (event : REv) : Nat :=
  match objById g card with
  | some object => g.picks (object.owner, rKey + g.evs.length)
  | none => pickG g candidates event

def discardTrace (g : Game) (card : Nat) : List (Nat × Nat × Nat) :=
  let rs := discardRows g card
  traceF (pickDiscard g card) rs.length rs (.move card .hand .graveyard {})

def replacedDiscard (g : Game) (card : Nat) : Option REv :=
  (repl (pickDiscard g card) (discardRows g card) (.move card .hand .graveyard {})).1

/-- Recover a public reveal from the chosen replacement trace, for the
actual hidden destination of the selected hand object. -/
def discardRevealDestination (g : Game) (card : Nat) (outcome : Option REv)
    (trace : List (Nat × Nat × Nat)) : Option Zone :=
  match outcome with
  | some (.move target .hand dest _) =>
    if target == card && dest != .hand && !publicZ dest && dest != .outside &&
        trace.any (fun (tag, _, _) => tag % 3 == 0 &&
          ((g.ext rTag)[tag / 3]?.bind parse).any (fun row => row.act == revealRedirectAct)) then
      some dest else none
  | _ => none

@[simp] theorem discardRevealDestination_empty (g : Game) (card : Nat) (outcome : Option REv) :
    discardRevealDestination g card outcome [] = none := by
  unfold discardRevealDestination
  split <;> simp

def hiddenDiscardReveal (g : Game) (card : Nat) : Option Zone :=
  let marked := (discardMadness g card).isSome
  let proposed := REv.move card .hand .graveyard {}
  let trace := if marked then discardTrace g card else traceG g proposed
  let outcome := if marked then replacedDiscard g card else replG g proposed
  discardRevealDestination g card outcome trace

def revealDiscardResult (start card : Nat) (dest : Option Zone) (g : Game) : Game :=
  { g with rvl := match dest with
    | none => g.rvl
    | some destination =>
      match (g.evs.drop start).find? (fun event => match event with
        | .zone old _ .hand to => old == card && to == destination
        | _ => false) with
      | some (.zone _ successor _ _) => g.rvl ++ [(successor, none)]
      | _ => g.rvl }

@[simp] theorem revealDiscardResult_none (start card : Nat) (g : Game) :
    revealDiscardResult start card none g = g := rfl

/-- A reveal is recorded only when the chosen hand card reaches the
hidden destination prescribed by the replacement. -/
def withDiscardReveal (card : Nat) (effect : EffI) : EffI :=
  lookL (fun g => (hiddenDiscardReveal g card).toList.map zc) fun
    | [destination] => .look (·.evs.length) fun start =>
      .seq effect (.book (revealDiscardResult start card (some (zd destination)))
        (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
    | _ => effect

theorem withDiscardReveal_none (card : Nat) (effect : EffI) (g : Game)
    (ordinary : hiddenDiscardReveal g card = none) :
    (withDiscardReveal card effect).run g = effect.run g := by
  simp [withDiscardReveal, lookL_run, ordinary]

private theorem rowRep_keepsHandMove (g : Game) (tag : Nat) (row : RRow)
    (card : Nat) (dest : Zone) (mods : EntM) (result : REv)
    (h : (rowRep g tag row).rewrite (.move card .hand dest mods) = some result) :
    ∃ to updated, result = .move card .hand to updated := by
  simp only [rowRep, rwT] at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · simp only [rw] at h
    split at h <;> simp_all only [REv.move.injEq, Option.some.injEq, reduceCtorEq]
    all_goals exact ⟨_, _, h.symm⟩

/-- Every surviving discard replacement moves the same source card from
its hand. Replacement rows may change the destination or entry data. -/
theorem replacedDiscard_source (g : Game) (card : Nat) (result : REv)
    (outcome : replacedDiscard g card = some result) :
    ∃ destination mods, result = .move card .hand destination mods := by
  refine replaceF_preserves (pickDiscard g card)
    (fun event => ∃ z m, event = REv.move card .hand z m)
    (discardRows g card).length (discardRows g card) (.move card .hand .graveyard {}) result
    ⟨_, _, rfl⟩ ?_ outcome
  intro row member event out shape rewrite
  obtain ⟨destination, mods, rfl⟩ := shape
  have normal (present : row ∈ rows g) : ∃ to updated, out = .move card .hand to updated := by
    rcases List.mem_append.mp present with storedRow | derivedRow
    · obtain ⟨entry, _, found⟩ := List.mem_filterMap.mp storedRow
      cases parsed : parse entry.1 with
      | none => simp [parsed] at found
      | some data =>
        simp only [parsed, Option.map_some, Option.some.injEq] at found
        subst row
        exact rowRep_keepsHandMove _ _ _ _ _ _ _ rewrite
    · rcases List.mem_append.mp derivedRow with regeneration | shield
      · obtain ⟨source, _, rfl⟩ := List.mem_map.mp regeneration
        cases rewrite
        exact ⟨_, _, rfl⟩
      · obtain ⟨source, _, rfl⟩ := List.mem_map.mp shield
        cases rewrite
        exact ⟨_, _, rfl⟩
  unfold discardRows at member
  split at member
  · rcases List.mem_append.mp member with ordinary | temporary
    · exact normal ordinary
    · simp only [List.mem_singleton] at temporary
      subst row
      cases destination <;> cases rewrite <;> exact ⟨_, _, rfl⟩
  · exact normal member

/-- Classify the result using the replacement effects that actually ran on
the discard, including madness. -/
def discardCostEvent (g : Game) (card : Nat) : CostEvent :=
  match replacedDiscard g card with
  | some event => .happens event
  | none =>
    match (discardTrace g card).getLast? with
    | none => .replaced
    | some (tag, _, _) =>
      if tag % 3 = 0 && ((g.ext rTag)[tag / 3]?.bind parse).any (·.act == 11)
      then .prohibited
      else .replaced

def recordReplacedDiscardMadness (before after : Game) (card : Nat) : Game :=
  { after with evs := match discardMadness before card with
    | some (flag, cost) =>
      if (discardTrace before card).any (fun row => row.1 == madnessReplacementTag (rows before))
      then (Mad.recordMadnessExileAt before.evs.length card flag cost after).evs else after.evs
    | none => after.evs }

def recordDiscardMadnessEffect (before : Game) (card : Nat) : EffI :=
  .book (fun after => recordReplacedDiscardMadness before after card)
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

end CR.ReplGame

namespace CR.ReplGame
open CR CR.Gm CR.GameValid CR.ReplOne

def discardInstructionTag : Nat := 209

private def markDiscardInstruction (mark : List (List Int)) : EffI :=
  .book (fun g => { g with ext := fun tag =>
    if tag = discardInstructionTag then mark else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- Mark this hand-to-graveyard instruction as a discard for the replacement pass. -/
def registeredDiscard (player card : Nat) : EffI :=
  withDiscardReveal card <| .look (fun g => if (Mad.chooseMadnessDiscard g player card).isSome then 1 else 0) fun available =>
    if available = 1 then
      .seq (markDiscardInstruction [[Int.ofNat card]])
        (.seq (discardEffect player card) (markDiscardInstruction []))
    else discardEffect player card

/-- Identify a discard by the original hand object in a newly recorded zone change. -/
def discardedSince (g : Game) (start card : Nat) : Bool :=
  (g.evs.drop start).any fun
    | .zone old _ .hand to => old == card && to != .hand
    | _ => false

private def markedMadness (q : GO → Bool) (z : Zone) (g : Game) : Option Nat :=
  if z != .graveyard || (g.ext discardInstructionTag).isEmpty then none else
    match evFirst q z g with
    | some (.move card .hand .graveyard _) =>
      if g.ext discardInstructionTag == [[Int.ofNat card]] && (discardMadness g card).isSome then
        some card else none
    | _ => none

def replFirst (q : GO → Bool) (z : Zone) : EffI :=
  let original := EffI.first q z
  let decode := dkG (fun i to => .move i to) (fun _ => original)
  .look (fun g => if (markedMadness q z g).isSome then 1 else 0) fun marked =>
    if marked = 1 then
      let data := fun g =>
        (markedMadness q z g).toList.flatMap fun card =>
          let outcome := (replacedDiscard g card).toList.flatMap enc
          let applied := (discardTrace g card).any (fun row => row.1 == madnessReplacementTag (rows g))
          let trigger := if applied then (discardMadness g card).toList.flatMap
            (fun (flag, cost) => [flag, cost]) else [0]
          card :: g.evs.length :: trigger.length :: trigger ++ outcome
      lookL data fun
        | card :: start :: len :: payload =>
          let writeBack := EffI.book (fun g => wbG (discardTrace g card) g)
            (fun g => wbG_book _ g)
          let move := ((dec (payload.drop len)).map decode).getD (.prims 0 [])
          match payload.take len with
          | [flag, cost] => .seq writeBack (.seq move
              (.book (Mad.recordMadnessExileAt start card flag cost)
                (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))
          | _ => .seq writeBack move
        | _ => original
    else evT (evFirst q z) decode original

theorem replFirst_unmarked (q : GO → Bool) (z : Zone) (g : Game)
    (clear : g.ext discardInstructionTag = []) :
    (replFirst q z).run g =
      (evT (evFirst q z) (dkG (fun i to => .move i to) (fun _ => .first q z)) (.first q z)).run g := by
  simp [replFirst, markedMadness, EffI.run, clear]

/-- A discard with registered madness resolves one replacement trace, preserves
its write-back, and records the madness trigger only from that trace. -/
theorem replFirst_discard_run (q : GO → Bool) (g : Game) (card flag cost : Nat)
    (marked : g.ext discardInstructionTag = [[Int.ofNat card]])
    (event : evFirst q .graveyard g = some (.move card .hand .graveyard {}))
    (selected : discardMadness g card = some (flag, cost)) :
    (replFirst q .graveyard).run g =
      let updated := wbG (discardTrace g card) g
      let moved := match replacedDiscard g card with
        | none => updated
        | some result =>
          (dkG (fun i to => .move i to) (fun _ => .first q .graveyard) result).run updated
      recordReplacedDiscardMadness g moved card := by
  have active : markedMadness q .graveyard g = some card := by
    simp [markedMadness, marked, event, selected]
  simp only [replFirst, EffI.run, active, Option.isSome_some, ite_true, lookL_run,
    Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases result : replacedDiscard g card <;>
    cases applied : (discardTrace g card).any
      (fun row => row.1 == madnessReplacementTag (rows g)) <;>
    simp [result, applied, selected, EffI.run, recordReplacedDiscardMadness, Mad.recordMadnessExileAt, dec_enc, show dec [] = none from rfl, runPrims] <;> rfl

/-- Printed “enters prepared” profiles, keyed by the entering
permanent's copiable name. -/
def intrinsicPreparedTag : Nat := 220

def prepareProfileForEntry (g : Game) (o : GO) : Option SB.Perm :=
  let (layout, profile) := CovW1_K11.insetNow g o
  if layout == Lay.prepare then profile else none

def intrinsicPrepareEligible (g : Game) (id : Nat) : Bool :=
  (findBf g id).any fun o =>
    (prepareProfileForEntry g o).isSome && !o.p.des.contains PrepareOne.designation

def prepareArrivedPermanent (id : Nat) : EffI :=
  .seq (.desig id PrepareOne.designation true) (.prepareCopy id prepareProfileForEntry)

def intrinsicPreparedArrivals (cursor : Nat) (g : Game) : List Nat :=
  (g.evs.drop cursor).filterMap fun
    | .zone _ id _ .battlefield =>
      if intrinsicPrepareEligible g id &&
          (findBf g id).any (fun o => (g.ext intrinsicPreparedTag).contains [(o.p.name : Int)]) then
        some id
      else none
    | _ => none

/-- Complete the designations and linked copies from the actual
battlefield arrivals before the next instruction starts. -/
def withPreparedEntries (effect : EffI) : EffI :=
  .look (fun g => if (g.ext intrinsicPreparedTag).isEmpty then 0 else g.evs.length + 1) fun
    | 0 => effect
    | cursor + 1 => .seq effect (lookL (intrinsicPreparedArrivals cursor) fun entries =>
        entries.foldr (fun id rest => .seq (prepareArrivedPermanent id) rest) (.prims 0 []))

theorem withPreparedEntries_idle (g : Game) (effect : EffI) (empty : g.ext intrinsicPreparedTag = []) :
    (withPreparedEntries effect).run g = effect.run g := by
  simp [withPreparedEntries, empty, EffI.run]

theorem withPreparedEntries_single (g : Game) (effect : EffI) (id : Nat)
    (configured : (g.ext intrinsicPreparedTag).isEmpty = false)
    (arrived : intrinsicPreparedArrivals g.evs.length (effect.run g) = [id]) :
    (withPreparedEntries effect).run g = (prepareArrivedPermanent id).run (effect.run g) := by
  simp only [withPreparedEntries, EffI.run, configured, Bool.false_eq_true, ite_false]
  rw [lookL_run, arrived]
  rfl

/-- 718.6a: the junkyard is a face-up pile of cards in command, indexed
by owner and the new object identity produced by the move. -/
def attractionJunkyardTag : Nat := 222

theorem astrotorium_move_to_graveyard (g : Game) (card : GO) (origin : Zone)
    (found : objById g card.p.id = some card) (marked : hasAstrotoriumBack g card = true) :
    let event := REv.move card.p.id origin .graveyard {}
    ∃ rule, attractionRule g event = some rule ∧ rule.applies event = true ∧
      rule.rewrite event = some (.move card.p.id origin .command {}) := by
  dsimp only
  simp only [attractionRule, found, Option.any_some, marked, ite_true, Option.some.injEq]
  exact ⟨_, rfl, by simp <;> rfl, rfl⟩

private def toZone : REv → Option Zone
  | .move _ _ destination _ => some destination
  | _ => none

private def attractionJunkyardMove (g : Game) (event : REv) : Option Nat := do
  let intrinsic ← attractionRule g event
  let ordinary := rows g
  let (result, attributed) ← (traceG g event).foldl (fun state (tag, _, _) => do
    let (previous, attributed) ← state
    let selected ← if tag == intrinsic.tag then some intrinsic else ordinary.find? (·.tag == tag)
    let next ← selected.rewrite previous
    return (next, tag == intrinsic.tag || (attributed && toZone previous == toZone next)))
    (some (event, false))
  if attributed then
    match result with
    | .move card _ .command _ => some card
    | _ => none
  else none

def markJunkyardArrival (old start : Nat) (g : Game) : Game :=
  match (g.evs.drop start).findSome? (fun
      | Event.zone id next _ .command => if id == old then some next else none
      | _ => none) with
  | none => g
  | some next =>
    match objById g next with
    | none => g
    | some card =>
      if card.zone != .command then g else
        { g with ext := fun tag => if tag == attractionJunkyardTag then
            g.ext tag ++ [[Int.ofNat card.owner, Int.ofNat next]] else g.ext tag }

theorem markJunkyardArrival_book (old start : Nat) : BookOnly (markJunkyardArrival old start) := by
  intro g
  unfold markJunkyardArrival
  split
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

theorem markJunkyardArrival_extOnly (old start : Nat) (g : Game) :
    ∃ ext, markJunkyardArrival old start g = { g with ext } ∧
      ∀ tag ≠ attractionJunkyardTag, ext tag = g.ext tag := by
  unfold markJunkyardArrival
  split
  · exact ⟨g.ext, rfl, fun _ _ => rfl⟩
  · split
    · exact ⟨g.ext, rfl, fun _ _ => rfl⟩
    · split
      · exact ⟨g.ext, rfl, fun _ _ => rfl⟩
      · exact ⟨_, rfl, fun tag other => by simp [other]⟩

def attractionJunkyard (owner : Nat) (g : Game) : List Nat :=
  (g.ext attractionJunkyardTag).filterMap fun
    | [seat, id] =>
      if seat == Int.ofNat owner && (objById g id.toNat).any
        (fun card => card.zone == .command && card.owner == owner && !downNow g card.p.id) then some id.toNat else none
    | _ => none

theorem attractionJunkyard_faceUpCommand (owner id : Nat) (g : Game)
    (listed : id ∈ attractionJunkyard owner g) :
    ∃ card, objById g id = some card ∧ card.zone = .command ∧
      card.owner = owner ∧ downNow g card.p.id = false := by
  unfold attractionJunkyard at listed
  obtain ⟨row, _, selected⟩ := List.mem_filterMap.mp listed
  cases row with
  | nil => contradiction
  | cons seat rest =>
    cases rest with
    | nil => contradiction
    | cons entry tail =>
      cases tail with
      | cons _ _ => contradiction
      | nil =>
        dsimp only at selected
        split at selected
        · rename_i allowed
          cases selected
          have present : ((objById g entry.toNat).any
              (fun card => card.zone == .command && card.owner == owner && !downNow g card.p.id)) = true :=
            (Bool.and_eq_true_iff.mp allowed).2
          cases found : objById g entry.toNat with
          | none => simp [found] at present
          | some card =>
            exact ⟨card, rfl, by simpa [found, Bool.and_assoc] using present⟩
        · contradiction

/-- Record only the completed arrival. Merely proposing or redirecting
a move never places a card in its owner's junkyard. -/
def withAttractionArrival (read : Game → Option REv) (effect : EffI) : EffI :=
  lookL (fun g => match (read g).bind (attractionJunkyardMove g) with
    | none => []
    | some old => [old, g.evs.length]) fun
      | [old, start] => .seq effect (.book (markJunkyardArrival old start) (markJunkyardArrival_book old start))
      | _ => effect

theorem withAttractionArrival_idle (read : Game → Option REv) (effect : EffI) (g : Game)
    (empty : g.ext astrotoriumBackTag = []) :
    (withAttractionArrival read effect).run g = effect.run g := by
  simp only [withAttractionArrival, lookL_run]
  cases supplied : read g with
  | none => rfl
  | some evt =>
    cases evt <;> try rfl
    case move id origin destination mods =>
      cases present : objById g id <;>
        simp [attractionJunkyardMove, attractionRule, hasAstrotoriumBack, empty, present]

/-- Discard choices using a dedicated keyword path do not take the
ordinary first-card move branch. -/
def ordinaryFirstEvent (choose : GO → Bool) (destination : Zone) (g : Game) : Option REv :=
  if (markedMadness choose destination g).isSome then none else evFirst choose destination g

/-- Wrap each event-producing instruction in the replacement step. -/
def replT : EffI → EffI
  | .prims src ps => ps.foldr (fun q acc => .seq (replacePrimitive src q) acc) (.prims src [])   -- R8 core item 5: each primitive as written runs on the keyword-aware path
  | .draw pl => evT (fun _ => some (.draw pl)) (dkG (fun i z => .move i z) (fun _ => .draw pl)) (.draw pl)
  | .leave t z => withPhaseReturns (withExileReturns (evT (evMove t z) (dkG (fun i z => .leave i z) (fun _ => .leave t z)) (.leave t z)))
  | .move t z => withPhaseReturns (withExileReturns (withPreparedEntries (withAttractionArrival (evMove t z)
      (evT (evMove t z) (dkG (fun i z => .move i z) (fun _ => .move t z)) (.move t z)))))
  | .first q z => withPhaseReturns (withExileReturns (withPreparedEntries
      (withAttractionArrival (ordinaryFirstEvent q z) (replFirst q z))))
  | .destroy t rz => withPhaseReturns (withExileReturns (evT
      (fun g => (findBf g t).bind fun o => if o.p.has SB.Flag.indestr then none else some (.destroy t))
      (dkG (fun i z => .destroy i (fun _ => z)) (fun _ => .destroy t rz)) (.destroy t rz)))
  | .sacrifice t rz => withPhaseReturns (withExileReturns
      (evT (fun g => (findBf g t).map fun o => .move t .battlefield (finAfter o (rz .graveyard)) {})
        (dkG (fun i z => .sacrifice i (fun _ => z)) (fun _ => .sacrifice t rz)) (.sacrifice t rz)))
  | .token p => replToken p
  | .tokenOf pk => .lookToken pk fun
      | none => .book id id_book
      | some p => if p.nonperm then .book id id_book else replToken p
  | .putOnto t h => withPreparedEntries (withAttractionArrival (evMove t .battlefield)
      (evT (evMove t .battlefield) (dkG (fun i z => if z = .battlefield then .putOnto i h else .move i z) (fun _ => .putOnto t h)) (.putOnto t h)))
  | .putOntoC t => withPreparedEntries (withAttractionArrival (evMove t .battlefield)
      (evT (evMove t .battlefield) (dkG (fun i z => if z = .battlefield then .putOntoC i else .move i z) (fun _ => .putOntoC t)) (.putOntoC t)))
  | .fromOut pl q z => withPreparedEntries (replFromOut pl q z)
  | .tap t on => evT (fun _ => some (.tap t on)) (dkG (fun i z => .move i z) (fun _ => .tap t on)) (.tap t on)   -- R8 701.26
  | .attach a t => evT (fun _ => some (.attach a t false)) (dkG (fun i z => .move i z) (fun _ => .attach a t)) (.attach a t)   -- R8 701.3
  | .attachP a q => evT (fun _ => some (.attach a q true)) (dkG (fun i z => .move i z) (fun _ => .attachP a q)) (.attachP a q)
  | .lose who => loseT who   -- R8 104.3 / 614.17: a player loses unless a row replaces it by nothing ("can't lose"); those rows write back
  | .control target player => controlWithLossEvent target player
  | .primsK src ps => ps.foldr (fun q acc => .seq (replacePrimitive src q) acc) (.prims src [])
  | .seq a b => .seq (replT a) (replT b)
  | .under e pl => .under (replT e) pl
  | .bind e k => .bind (replT e) (fun n => replT (k n))
  | .choose pl k imp d n fe o => .choose pl k imp d n fe (fun i => replT (o i))
  | .look r k => .look r (fun i => replT (k i))
  | .lookToken r k => .lookToken r (fun i => replT (k i))
  | e => e

#guard
  let living : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let creature : SB.Perm :=
    { id := 2, name := 10, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false,
      creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let inset := { creature with name := 20, creatureOrBattle := false, ctype := 2 ^ SB.CT.instant }
  let card : GO := { zone := .hand, p := creature, nrm := some creature, alt := [inset], lay := Lay.prepare }
  let game (registered redirected : Bool) : Game :=
    { objs := [card], pls := [living], fresh := 3, ext := fun tag =>
      if tag == intrinsicPreparedTag && registered then [[10]]
      else if tag == rTag && redirected then [[-1, 0, 6, 2, zc .hand, zc .battlefield, 2, zc .exile, 0, -1, 0]]
      else [] }
  let hasCopy (g : Game) := (objById g 4).any fun o =>
    o.zone == .exile && o.p.name == 20 && PrepareOne.sourceOf o == some 3
  let next : EffI := .look (fun g => if hasCopy g then 1 else 0) fun value =>
    if value == 1 then .prims 0 [.life 0 1] else .prims 0 []
  let effect := replT (.seq (.move 2 .battlefield) next)
  let entered := effect.run (game true false)
  let redirected := effect.run (game true true)
  let ordinary := effect.run (game false false)
  let chosen := (replT (.first (fun o => o.p.id == 2) .battlefield)).run (game true false)
  (entered.pls.map (·.life) == [21]) &&
    (findBf entered 3).any (fun o => o.p.des.contains PrepareOne.designation) &&
    hasCopy chosen && !hasCopy ordinary && !hasCopy redirected &&
    (objById redirected 3).any (·.zone == .exile)

#guard
  let card : GO :=
    { zone := .battlefield, owner := 1, p :=
      { id := 2, name := 20, ctrl := 0, tough := 1, damage := 0, dt := false, legend := false } }
  let game : Game :=
    { objs := [card], pls := [], fresh := 3,
      ext := fun tag => if tag == astrotoriumBackTag then [[2]] else [] }
  let discarded := (replT (.move 2 .graveyard)).run game
  let selected := (replT (.first (fun o => o.p.id == 2) .graveyard)).run game
  let ordinaryCommand := (replT (.move 2 .command)).run game
  let movedAgain := (replT (.move 3 .exile)).run discarded
  attractionJunkyard 1 discarded == [3] && attractionJunkyard 1 selected == [3] &&
    (attractionJunkyard 0 discarded).isEmpty &&
    (attractionJunkyard 1 ordinaryCommand).isEmpty && (attractionJunkyard 1 movedAgain).isEmpty

private theorem replT_lookN (read : Game → List Nat) (next : List Nat → EffI)
    (count index : Nat) (acc : List Nat) :
    replT (lookN read count index acc next) =
      lookN read count index acc (fun values => replT (next values)) := by
  induction count generalizing index acc with
  | zero => rfl
  | succ count ih =>
    simp only [lookN, replT]
    congr
    funext value
    exact ih _ _

theorem replT_lookL (read : Game → List Nat) (next : List Nat → EffI) :
    replT (lookL read next) = lookL read (fun values => replT (next values)) := by
  simp only [lookL, replT]
  congr
  funext count
  exact replT_lookN read next count 0 []

/-- 121.7: a replacement or prevention effect that produces card draws
finishes the remaining event first. Each draw then receives its own
replacement pass on the state left by the preceding draw. -/
def replacementDrawsAfter (remaining : EffI) (players : List Nat) : EffI :=
  .seq remaining
    (players.foldr (fun player next => .seq (replT (.draw player)) next) (.prims 0 []))

theorem replacementDrawsAfter_run (remaining : EffI) (players : List Nat) (g : Game) :
    (replacementDrawsAfter remaining players).run g =
      players.foldl (fun state player => (replT (.draw player)).run state) (remaining.run g) := by
  unfold replacementDrawsAfter
  change EffI.run (players.foldr _ _) (remaining.run g) = _
  generalize remaining.run g = state
  induction players generalizing state with
  | nil => rfl
  | cons player rest ih =>
    change EffI.run (rest.foldr _ _) ((replT (.draw player)).run state) = _
    exact ih _

private def objectProfileInRange (g : Game) (protector : Nat → Option Nat) (controller : Nat) (o : GO) : Bool :=
  if o.zone == .battlefield then
    let current := UNow.uNow g.tbase g o o.p.id
    combatSeatInRange g controller current.ctrl ||
      (o.p.hasType SB.CT.battle && (protector o.p.id).any (combatSeatInRange g controller))
  else combatSeatInRange g controller (holderOf o)

private def primitiveObjectInRange (g : Game) (protector : Nat → Option Nat) (controller id : Nat) : Bool :=
  (objById g id).any (objectProfileInRange g protector controller)

/-- 801.5a: subjects of a choice are checked against the chooser's
range when the effect runs. The effect can impose additional eligibility rules. -/
def subjectInRange (g : Game) (protector : Nat → Option Nat) (chooser : Nat) : Tgt → Bool
  | .obj id => primitiveObjectInRange g protector chooser id
  | .pl player => liveP g player && combatSeatInRange g chooser player

def subjectChoiceFeasible (protector : Game → Nat → Option Nat) (chooser : Nat)
    (candidates : List Tgt) (allowed : Game → Tgt → Bool) (g : Game) (index : Nat) : Bool :=
  candidates[index]?.any fun subject => subjectInRange g (protector g) chooser subject && allowed g subject

/-- Choose an object or player as part of an effect. An empty legal
selection leaves the instruction with no subject. Ordinary mode choices
can continue to use the unrestricted choice constructor. -/
def chooseRangedSubject (protector : Game → Nat → Option Nat) (chooser key : Nat)
    (candidates : List Tgt) (allowed : Game → Tgt → Bool) (next : Tgt → EffI) : EffI :=
  .choose chooser key false candidates.length candidates.length
    (subjectChoiceFeasible protector chooser candidates allowed) fun index =>
      match candidates[index]? with
      | some subject => next subject
      | none => .prims 0 []

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let battle : GO := { zone := .battlefield, p :=
    { id := 5, ctrl := 2, name := 1, tough := 1, damage := 0, dt := false, legend := false
      ctype := 2 ^ SB.CT.battle, siege := true } }
  let game := withCombatRanges
    { objs := [battle], pls := List.replicate 4 player, fresh := 6 } (fun _ => some 1)
  let next : Tgt → EffI
    | .obj _ => .prims 0 [.life 0 4]
    | .pl player => .prims 0 [.life player 2]
  let choose := chooseRangedSubject (fun _ _ => some 1) 0 0 [.pl 2, .obj 5, .pl 1]
    (fun _ _ => true) next
  let blocked := chooseRangedSubject (fun _ _ => none) 0 0 [.pl 2, .obj 5]
    (fun _ _ => true) next
  (choose.run game).pls.map (·.life) == [24, 20, 20, 20] &&
    (blocked.run game).pls.map (·.life) == [20, 20, 20, 20]

/-- 801.10/801.13a: test the recipient of a primitive against the
effect controller's range. A battle may also be reached through its protector. -/
def primitiveRecipientInRange (g : Game) (protector : Nat → Option Nat) (controller : Nat) : Prim → Bool
  | .dmgPl player _ _ | .life player _ | .poison player _ =>
    combatSeatInRange g controller player
  | .dmg id _ | .plus id _ | .minus id _ | .ctr id _ _ | .unctr id _ _
  | .loy id _ | .heal id _ => primitiveObjectInRange g protector controller id

def guardInstruction (allowed : Game → Bool) (effect : EffI) : EffI :=
  .look (fun g => if allowed g then 1 else 0)
    (fun result => if result = 1 then effect else .prims 0 [])

def guardPrimitives (protector : Game → Nat → Option Nat) (controller source : Nat)
    (keywordAware : Bool) : List Prim → EffI
  | [] => .prims source []
  | part :: rest =>
    let instruction := if keywordAware then EffI.primsK source [part] else .prims source [part]
    .seq (guardInstruction (fun g => primitiveRecipientInRange g (protector g) controller part) instruction)
      (guardPrimitives protector controller source keywordAware rest)

/-- Select the first eligible card within range before running its move
replacement. Keep the first-card instruction for its discard handling. -/
def rangedFirst (protector : Game → Nat → Option Nat) (controller : Nat)
    (query : GO → Bool) (destination : Zone) : EffI :=
  .look (fun g =>
    match evFirst (fun o => query o && objectProfileInRange g (protector g) controller o) destination g with
    | some (.move id _ _ _) => id + 1
    | _ => 0) fun
      | 0 => .prims 0 []
      | id + 1 => .first (fun o => o.p.id == id && query o) destination

theorem rangedFirst_selects (protector : Game → Nat → Option Nat) (controller : Nat)
    (query : GO → Bool) (destination : Zone) (g : Game) (id : Nat) (origin : Zone)
    (selected : evFirst (fun o => query o && objectProfileInRange g (protector g) controller o) destination g =
      some (.move id origin destination {})) :
    (rangedFirst protector controller query destination).run g =
      (EffI.first (fun o => o.p.id == id && query o) destination).run g := by
  simp [rangedFirst, EffI.run, selected]

/-- Apply the in-place part of a generic effect only to objects in range.
The existing bookkeeping step still runs on the resulting game. -/
def rangedObjectChange (protector : Game → Nat → Option Nat) (controller : Nat)
    (changeObject : Game → GO → GO) (book : Game → Game)
    (keeps : ∀ g, Kept (changeObject g)) (onlyBook : BookOnly book) : EffI :=
  .gen (fun g o => if objectProfileInRange g (protector g) controller o then changeObject g o else o) book
    (fun g o => by
      dsimp only
      split
      · exact keeps g o
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩) onlyBook

theorem rangedObjectChange_keeps_outside (protector : Game → Nat → Option Nat) (controller : Nat)
    (changeObject : Game → GO → GO) (book : Game → Game) (keeps : ∀ g, Kept (changeObject g))
    (onlyBook : BookOnly book) (g : Game) (o : GO) (member : o ∈ g.objs)
    (outside : objectProfileInRange g (protector g) controller o = false) :
    o ∈ ((rangedObjectChange protector controller changeObject book keeps onlyBook).run g).objs :=
  List.mem_map.mpr ⟨o, member, by simp [outside]⟩

/-- Test explicit recipients as each instruction executes, including
instructions selected by continuations and rewritten by replacements. -/
def guardEffectRange (protector : Game → Nat → Option Nat) (controller : Nat) : EffI → EffI
  | .first query destination => rangedFirst protector controller query destination
  | .gen changeObject book keeps onlyBook => rangedObjectChange protector controller changeObject book keeps onlyBook
  | .prims source parts => guardPrimitives protector controller source false parts
  | .primsK source parts => guardPrimitives protector controller source true parts
  | effect@(.leave id _) | effect@(.move id _) | effect@(.tap id _) | effect@(.animate id)
  | effect@(.typeC id _ _ _ _ _ _ _) | effect@(.joinAtk id _ _) | effect@(.desig id _ _)
  | effect@(.prepareCopy id _) | effect@(.destroy id _) | effect@(.sacrifice id _) | effect@(.putOntoC id) =>
    guardInstruction (fun g => primitiveObjectInRange g (protector g) controller id) effect
  | effect@(.draw player) | effect@(.emblem player) | effect@(.bottom player _)
  | effect@(.arrange player _ _ _ _) | effect@(.fromOut player _ _) =>
    guardInstruction (fun g => combatSeatInRange g controller player) effect
  | effect@(.control id player) | effect@(.attachP id player) | effect@(.offerCopy player id) =>
    guardInstruction (fun g =>
      primitiveObjectInRange g (protector g) controller id && combatSeatInRange g controller player) effect
  | effect@(.attach id host) | effect@(.putOnto id host) =>
    guardInstruction (fun g =>
      primitiveObjectInRange g (protector g) controller id &&
        primitiveObjectInRange g (protector g) controller host) effect
  | .lose who => .lose fun g => (who g).filter (combatSeatInRange g controller)
  | .seq left right => .seq (guardEffectRange protector controller left) (guardEffectRange protector controller right)
  | .under effect player =>
    guardInstruction (fun g => combatSeatInRange g controller player)
      (.under (guardEffectRange protector controller effect) player)
  | .bind effect next =>
    .bind (guardEffectRange protector controller effect) (fun result => guardEffectRange protector controller (next result))
  | .choose player key optional fallback count valid next =>
    .choose player key optional fallback count valid (fun selected => guardEffectRange protector controller (next selected))
  | .look read next => .look read (fun result => guardEffectRange protector controller (next result))
  | .lookToken read next => .lookToken read (fun result => guardEffectRange protector controller (next result))
  | effect => effect

/-- The original instruction and replacement output use the same
controller's range. -/
def rangedReplacement (protector : Game → Nat → Option Nat) (controller : Nat) (effect : EffI) : EffI :=
  guardEffectRange protector controller (replT (guardEffectRange protector controller effect))

#guard
  let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let face : SB.Perm :=
    { id := 1, name := 1, ctrl := 2, tough := 2, damage := 0, dt := false, legend := false,
      creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let far : GO := { zone := .battlefield, owner := 2, p := face }
  let near : GO := { zone := .battlefield, owner := 1, p := { face with id := 2, ctrl := 1 } }
  let before := withCombatRanges
    { objs := [far, near], pls := List.replicate 4 seat, fresh := 3, ext := fun tag =>
        if tag == rTag then [[-1, 0, 6, 2, zc .battlefield, zc .exile, 2, zc .hand, 0, -1, 0]] else [] }
    (fun _ => some 1)
  let effect := rangedReplacement (fun _ _ => none) 0 (.first (fun _ => true) .exile)
  let after := effect.run before
  let controlled := effect.run { before with ctleffs := [(1, 1, .game)] }
  let change (o : GO) : GO := { o with p := { o.p with tapped := true } }
  let tapAll := EffI.gen (fun _ => change) id (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) id_book
  let tapped := (rangedReplacement (fun _ _ => none) 0 tapAll).run before
  (findBf tapped 1).any (fun o => !o.p.tapped) && (findBf tapped 2).any (·.p.tapped) &&
    (findBf after 1).isSome && (findBf after 2).isNone &&
    (objById after 3).any (fun o => o.zone == .hand && o.owner == 1) &&
    (findBf controlled 1).isNone && (findBf controlled 2).isSome &&
    (objById controlled 3).any (fun o => o.zone == .exile && o.owner == 2)

/-- the lowest tier among the rows applying to event e (none applies: 5, the tier of an ordinary replacement) -/
def lowTier (g : Game) (e : REv) : Nat := ((cands (rows g) e).head?.map (·.tier)).getD 5

/-- 614.11 / 616.1 (R8): the affected player's ONE choice among the replacements of their draw: the card
data's "instead of drawing" (RCtx.drawR, e.g. dredge; an ordinary replacement, tier 5) and the game's rows.
Index 0 picks the card data's; any other index lets the one step choose among the rows -/
def drawPick (g : Game) (ap : Nat) : Bool := g.picks (ap, rKey + g.evs.length) == 0

/-- 504.1 / 614.11 (core item 2): the draw step's draw. The card data's "instead of drawing" (RCtx.drawR)
and the game's rows applying to the draw are offered in the SAME 616.1 choice: a row of a lower tier
(616.1a self-replacement, 614.17c can't) goes first; otherwise the drawing player picks (drawPick). With
neither, none (the draw step's own draw, GameValidStackP7.drawC) -/
def drawWith (d : Game → Nat → Option EffI) (g : Game) (ap : Nat) : Option EffI :=
  if (rows g).any (·.applies (.draw ap)) then
    match d g ap with
    | some e => if lowTier g (.draw ap) < 5 || !drawPick g ap then some (replT (.draw ap)) else some e
    | none => some (replT (.draw ap))
  else d g ap

/-- with no card-data replacement and no applicable row, the draw step draws as before -/
theorem drawWith_none (d : Game → Nat → Option EffI) (g : Game) (ap : Nat) (hd : d g ap = none)
    (h : ∀ r ∈ rows g, r.applies (.draw ap) = false) : drawWith d g ap = none := by
  unfold drawWith; rw [if_neg]; · exact hd
  simp only [List.any_eq_true, not_exists, not_and]; intro r hr; simp [h r hr]

/-- with no applicable row, the card data's replacement is the draw step's draw (the old behaviour) -/
theorem drawWith_norow (d : Game → Nat → Option EffI) (g : Game) (ap : Nat)
    (h : ∀ r ∈ rows g, r.applies (.draw ap) = false) : drawWith d g ap = d g ap := by
  unfold drawWith; rw [if_neg]
  simp only [List.any_eq_true, not_exists, not_and]; intro r hr; simp [h r hr]

/-- THEOREM (614.11 / 616.1 one choice): card data and rows both replace the draw, no row of a lower tier:
the drawing player's choice decides; index 0 = the card data's replacement, else the rows' -/
theorem drawWith_choice (d : Game → Nat → Option EffI) (g : Game) (ap : Nat) (e : EffI) (hd : d g ap = some e)
    (ha : ∃ r ∈ rows g, r.applies (.draw ap) = true) (ht : lowTier g (.draw ap) = 5) :
    drawWith d g ap = if drawPick g ap then some e else some (replT (.draw ap)) := by
  unfold drawWith; rw [if_pos (List.any_eq_true.mpr (by obtain ⟨r, hr, h⟩ := ha; exact ⟨r, hr, h⟩)), hd]
  simp only [ht, Nat.lt_irrefl, decide_false, Bool.false_or]
  cases drawPick g ap <;> rfl

/-- THEOREM (616.1a / 614.17c before the card data's choice): a row of a lower tier applies: the rows go first -/
theorem drawWith_low (d : Game → Nat → Option EffI) (g : Game) (ap : Nat)
    (ha : ∃ r ∈ rows g, r.applies (.draw ap) = true) (ht : lowTier g (.draw ap) < 5) :
    drawWith d g ap = some (replT (.draw ap)) := by
  unfold drawWith; rw [if_pos (List.any_eq_true.mpr (by obtain ⟨r, hr, h⟩ := ha; exact ⟨r, hr, h⟩))]
  split <;> simp [ht]

/-- what drawWith hands the loop is the card data's or the one step's draw -/
theorem drawWith_cases (d : Game → Nat → Option EffI) (g : Game) (ap : Nat) (e : EffI) (h : drawWith d g ap = some e) :
    d g ap = some e ∨ e = replT (.draw ap) := by
  unfold drawWith at h; split at h
  · split at h
    · rename_i e' he; split at h
      · exact .inr (Option.some.inj h).symm
      · exact .inl (he.trans h)
    · exact .inr (Option.some.inj h).symm
  · exact .inl h

/-! ## combat damage (510.2) through the game's rows -/

/-- a row of the one list seen as a replacement of a damage primitive from source `src` (tag shifted by `off`) -/
def unP (off src : Nat) (r : Rep REv) : Rep Prim where
  tag := off + r.tag
  tier := r.tier
  applies := fun q => r.applies (.prim src q)
  rewrite := fun q => match r.rewrite (.prim src q) with
    | none => none
    | some (.prim _ q') => some q'
    | some _ => some q

/-- the stored rows without state (no amount to use up, not one-shot): they need no write-back -/
def stateless (g : Game) : List (Rep REv) :=
  (g.ext rTag).zipIdx.filterMap fun p => (parse p.1).bind fun r => if r.act = 1 ∨ r.once = true then none else some (rowRep g (3 * p.2) r)

/-- first tag above every card-data row: the game's rows never share a tag with them (614.5 stays per row) -/
def offOf (xs : List (Rep Prim)) : Nat := xs.foldl (fun m r => max m (r.tag + 1)) 0

/-- the loop's combat replacement list: the card data's rows for this source, then the game's stateless rows -/
def withRows (xs : List (Rep Prim)) (g : Game) (sp : SB.Perm) : List (Rep Prim) :=
  xs ++ (stateless g).map (unP (offOf xs) sp.id)

/-! ## 614.10: skipping a step -/

def stepCode : Step → Nat
  | .untap => 0 | .upkeep => 1 | .draw => 2 | .main1 => 3 | .beginCombat => 4 | .attackers => 5
  | .blockers => 6 | .damage => 7 | .endCombat => 8 | .main2 => 9 | .endStep => 10 | .cleanup => 11

/-- 500.1: the phase of a step: 0 beginning, 1 precombat main, 2 combat, 3 postcombat main, 4 ending -/
def phaseOf : Step → Nat
  | .untap | .upkeep | .draw => 0 | .main1 => 1 | .beginCombat | .attackers | .blockers | .damage | .endCombat => 2
  | .main2 => 3 | .endStep | .cleanup => 4

def phaseFirst (st : Step) : Bool := st == .untap || st == .main1 || st == .beginCombat || st == .main2 || st == .endStep
def phaseLast (st : Step) : Bool := st == .draw || st == .main1 || st == .endCombat || st == .main2 || st == .cleanup

/-- R8 (614.10): skip event codes: a step = its step code (0-11), a phase = 20 + phase, a turn = 30 -/
def phaseCode (st : Step) : Nat := 20 + phaseOf st
def turnCode : Nat := 30

inductive SkipUnit where
  | turn
  | phase (step : Step)
  | step (step : Step)

def SkipUnit.code : SkipUnit → Nat
  | .turn => turnCode
  | .phase position => phaseCode position
  | .step position => stepCode position

/-- Team rows keep their team when the representative changes. Only a
skip event interprets them as its current seat's replacement. -/
def teamSkipPattern : Nat := 21

def skipNextForPlayers (players : List Nat) (unit : SkipUnit) : EffI :=
  .book (fun g =>
    let shared := teamTurns g
    let recipients := if shared then (players.map (teamOf g)).eraseDups else players.eraseDups
    let rows := recipients.map fun recipient =>
      [-1, 0, Int.ofNat (if shared then teamSkipPattern else 9), Int.ofNat recipient,
        Int.ofNat unit.code, -1, 0, 0, 0, -1, 1]
    { g with ext := fun tag => if tag = rTag then g.ext tag ++ rows else g.ext tag })
    (fun g => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem shared_skip_grant_rows (players : List Nat) (unit : SkipUnit) (g : Game) (shared : teamTurns g = true) :
    ((skipNextForPlayers players unit).run g).ext rTag =
      g.ext rTag ++ ((players.map (teamOf g)).eraseDups.map fun team =>
        [-1, 0, Int.ofNat teamSkipPattern, Int.ofNat team, Int.ofNat unit.code, -1, 0, 0, 0, -1, 1]) := by
  simp [skipNextForPlayers, EffI.run, shared]

private def skipRowForSeat (g : Game) (player : Nat) (row : List Int) : List Int :=
  match row with
  | source :: self :: pattern :: team :: rest =>
    if pattern == Int.ofNat teamSkipPattern && team == Int.ofNat (teamOf g player) then
      source :: self :: 9 :: Int.ofNat player :: rest
    else row
  | _ => row

/-- Interpret team skip rows for the requested seat without changing row
positions, so the trace can consume the original one-shot registration. -/
def skipRulesGame (g : Game) (player : Nat) : Game :=
  if teamTurns g then
    { g with ext := fun tag => if tag = rTag then (g.ext tag).map (skipRowForSeat g player) else g.ext tag }
  else g

def skipOutcome (g : Game) (player code : Nat) : Option REv :=
  replG (skipRulesGame g player) (.skip player code)

/-- R8: the store tag of the skips in progress: rows [player, 0 turn / 1 phase, phase, turn tag (Game.cleanups)] -/
def skTag : Nat := 90

def mkTurn (g : Game) (pl : Nat) : List Int := [(pl : Int), 0, 0, (g.cleanups : Int)]
def mkPhase (g : Game) (pl : Nat) (st : Step) : List Int := [(pl : Int), 1, (phaseOf st : Int), (g.cleanups : Int)]

def turnMarked (g : Game) (pl : Nat) : Bool := (g.ext skTag).contains (mkTurn g pl)

def phaseMarked (g : Game) (pl : Nat) (st : Step) : Bool := (g.ext skTag).contains (mkPhase g pl st)

/-- A previously skipped turn or phase still covers this step. -/
def marked (g : Game) (pl : Nat) (st : Step) : Bool := turnMarked g pl || phaseMarked g pl st

/-- R10 (614.10b): the outcome of the one step on a skip event means "skipped": replaced by nothing, or by the
skip-then-act result (.act src 2) -/
def skd : Option REv → Bool
  | none => true
  | some (.act _ 2) => true
  | _ => false
/-- the source whose skip-then-act row skipped it -/
def thenOf : Option REv → List (List Int)
  | some (.act s 2) => [[-1, (s : Int)]]
  | _ => []
/-- 614.10: a turn is skipped when its beginning (its untap step) is replaced by nothing; a phase when its
first step begins (once started, it can no longer be skipped: the skip waits, 614.10) -/
def turnSkip (g : Game) (pl : Nat) (st : Step) : Bool := st == .untap && skd (skipOutcome g pl turnCode)
def phaseSkip (g : Game) (pl : Nat) (st : Step) : Bool := phaseFirst st && skd (skipOutcome g pl (phaseCode st))

/-- 614.10 / 500.11: a step of player pl is skipped when the one step on the game's rows replaces it, its phase
or its turn by nothing (one-shot "skip your next ..." rows included: the step advance writes them back, skipWb) -/
def skipNow (g : Game) (pl : Nat) (st : Step) : Bool :=
  skd (skipOutcome g pl (stepCode st)) || marked g pl st || turnSkip g pl st || phaseSkip g pl st

/-- 614.7 and 614.10a: a containing turn or phase is considered first.
A step that never starts cannot use up its own pending replacement. -/
def winningSkipCode (g : Game) (pl : Nat) (st : Step) : Option Nat :=
  if turnMarked g pl then none
  else if turnSkip g pl st then some turnCode
  else if phaseMarked g pl st then none
  else if phaseSkip g pl st then some (phaseCode st)
  else if skd (skipOutcome g pl (stepCode st)) then some (stepCode st)
  else none

/-- Preserve a skip mark through its last step and only record a
follow-up from the replacement that skipped the enclosing unit. -/
def marks (g : Game) (pl : Nat) (st : Step) : List (List Int) :=
  let skip := winningSkipCode g pl st
  let l0 := g.ext skTag
  let l1 := if skip == some turnCode then l0 ++ [mkTurn g pl] else l0
  let l2 := if skip == some (phaseCode st) then l1 ++ [mkPhase g pl st] else l1
  let l3 := if phaseLast st then l2.filter (· != mkPhase g pl st) else l2
  let l4 := if st == .cleanup then l3.filter (· != mkTurn g pl) else l3
  l4 ++ thenOf (skip.bind fun code => skipOutcome g pl code)

/-- Only the replacement that skipped the unit is consumed. -/
def skipWb (g : Game) (pl : Nat) (st : Step) : Game :=
  let tr := ((winningSkipCode g pl st).map fun code => traceG (skipRulesGame g pl) (.skip pl code)).getD []
  { g with ext := fun s => if s = skTag then marks g pl st else (wbG tr g).ext s }

#guard
  let turnRow : List Int := [-1, 0, 9, 0, Int.ofNat turnCode, -1, 0, 0, 0, -1, 1]
  let untapRow : List Int := [-1, 0, 9, 0, Int.ofNat (stepCode .untap), -1, 0, 0, 0, -1, 1]
  let upkeepRow : List Int := [-1, 0, 9, 0, Int.ofNat (stepCode .upkeep), -1, 0, 0, 0, -1, 1]
  let begin : Game := { objs := [], pls := [], fresh := 0, ext := fun key =>
    if key == rTag then [turnRow, untapRow, upkeepRow] else [] }
  let turnSkipped := skipWb begin 0 .untap
  let upkeepSkipped := skipWb turnSkipped 0 .upkeep
  let cleanup := skipWb upkeepSkipped 0 .cleanup
  turnSkipped.ext rTag == [untapRow, upkeepRow] &&
    upkeepSkipped.ext rTag == [untapRow, upkeepRow] &&
    (skipWb cleanup 0 .untap).ext rTag == [upkeepRow]

#guard
  let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let before : Game :=
    { objs := [], pls := List.replicate 4 seat, fresh := 0, team := some (· / 2), sharedTurnOption := true }
  let queued := (skipNextForPlayers [0, 1] .turn).run before
  let changedRepresentative := { queued with pls := [{ seat with lost := true }, seat, seat, seat] }
  let skipped := skipWb changedRepresentative 1 .untap
  (queued.ext rTag).length == 1 && turnSkip changedRepresentative 1 .untap &&
    !turnSkip changedRepresentative 2 .untap &&
    (skipped.ext rTag).isEmpty && turnMarked skipped 1

/-- R9 (614.10, item E): the skip marks cleared. Applied when a step is NOT skipped: a step that is taken
means no turn or phase skip of its player is in progress (a marked turn / phase skips every step of it),
so every mark still stored is stale (its phase ended at a step that was not visited, e.g. an added step
500.9 jumped past it) and is removed: a skip mark always ends at the first step taken -/
def clrSk (g : Game) : Game := { g with ext := fun t => if t = skTag then [] else g.ext t }
end CR.ReplGame

namespace CR.ReplGame
open CR CR.Gm CR.ReplOne

/-- R8 (614.17 / 305.1 / 601.2a / 116.2): a rules move of object i (playing a land, casting, an exile-from-hand
special action) is an event of the one step: it happens unless the step replaces it by nothing (a "can't" or
"instead nothing" row) -/
def moveDest (g : Game) (i : Nat) (fr to : Zone) : Option Zone :=
  match replG g (.move i fr to {}) with
  | some (.move _ _ z _) => some z
  | _ => none

/-- R9 (item C): the move happens (to moveDest: a row may send it elsewhere, 614.6) unless the step replaces it by
nothing or by another kind of event -/
def moveOK (g : Game) (i : Nat) (fr to : Zone) : Bool := (moveDest g i fr to).isSome

/-- R9 (601.2a, OWN CALL): a cast happens only when the card's move to the stack stays a move to the stack -/
def castOK (g : Game) (i : Nat) (fr : Zone) : Bool := moveDest g i fr .stack == some .stack

end CR.ReplGame

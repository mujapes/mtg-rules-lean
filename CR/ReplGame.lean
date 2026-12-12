import CR.ReplOne
import CR.GameValidP3
/-!
# Core item 2: the replacement rows live ON THE GAME, every effect event goes through `repl` (614-616)

* Rows are first-order DATA in the game's extension store, tag `rTag` (= 70): one `List Int` row per
  replacement / prevention effect in force: [src, self, pat, a, b, c, act, x, y, fin, once]
  (`RRow`); decoded to `Rep REv` by `rowRep`, a function defined after Prim and Game: no cycle.
* Rules-defined replacements are rows of the same list, read off the objects: 701.19a regeneration
  shields (GO.rgn) and 122.1c shield counters (`derived`).
* 616.1: the tier of a row is the RULE's (616.1a self-replacement 614.15 = data flag `self`; 616.1b
  control-on-entry act 9; everything else 616.1e); the affected player picks among the lowest tier
  through the loop's player-choice input Game.picks (key `rKey + evs.length`: one choice per moment).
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
  | .move i fr to m => [2, i, zc fr, zc to, b2n m.tap, m.p1, m.ctl]
  | .destroy i => [3, i]
  | .create p n => [4, p, n]
  | .skip p st => [5, p, st]
  | .act i k => [6, i, k]

def dec : List Nat → Option REv
  | 0 :: s :: r => some (.prim s (decP r))
  | [1, p] => some (.draw p)
  | [2, i, f, t, tp, p1, c] => some (.move i (zd f) (zd t) ⟨tp == 1, p1, c⟩)
  | [3, i] => some (.destroy i)
  | [4, p, n] => some (.create p n)
  | [5, p, st] => some (.skip p st)
  | [6, i, k] => some (.act i k)
  | _ => none

theorem dec_enc (e : REv) : dec (enc e) = some e := by
  cases e with
  | prim s q => simp only [enc, dec, decP_encP]
  | move i fr to m => cases m with | mk tp p1 c => cases tp <;> simp [enc, dec, zd_zc, b2n]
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
  intro g; unfold wbG; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩


/-! ## one event of an effect -/

/-- the write-back of event `ev` (read from the game before it changes) -/
def wbF (ev : Game → Option REv) (g : Game) : Game :=
  match ev g with
  | none => g
  | some e => wbG (traceG g e) g

theorem wbF_book (ev : Game → Option REv) : BookOnly (wbF ev) := by
  intro g; unfold wbF; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact wbG_book _ g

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
    (h : ∀ e, ev g = some e → ∀ r ∈ rows g, r.applies e = false) : (evT ev dk orig).run g = orig.run g := by
  rw [evT_run]
  cases hv : ev g with
  | none => rfl
  | some e =>
    have hn := h e hv
    have hr : replG g e = some e := repl_none _ _ _ hn
    have hw : wbF ev g = g := by
      unfold wbF; rw [hv]; simp only
      unfold wbG traceG; rw [traceF_none _ _ _ _ (cands_nil _ _ hn)]; rfl
    simp [hr, hw]

/-! ## what an outcome does -/

/-- 701.19a / 122.1c: the replacement's own result on a permanent -/
def actF (i k : Nat) (g : Game) (x : GO) : GO :=
  if x.p.id == i && onBf x then (if k = 0 then dRep g.cleanups x else shF x) else x

theorem actF_kept (i k : Nat) (g : Game) : Kept (actF i k g) := by
  intro o; unfold actF; split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem id_book : BookOnly (fun g => g) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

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

theorem ctlRow_book (nid pl : Nat) : BookOnly (ctlRow nid pl) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

def entE (m : EntM) (nid : Nat) : EffI :=
  .seq (if m.tap then .gen (tapF nid) (fun g => g) (tapF_kept nid) id_book else .book (fun g => g) id_book)
    (.seq (.prims nid [.plus nid m.p1])
      (if 0 < m.ctl then .book (ctlRow nid (m.ctl - 1)) (ctlRow_book nid (m.ctl - 1)) else .book (fun g => g) id_book))

/-- the general outcome decoder (moves and tokens get theirs from the instruction) -/
def dkG (mk : Nat → Zone → EffI) (tok : Nat → EffI) : REv → EffI
  | .prim s q => .prims s [q]
  | .draw p => .draw p
  | .move i _ to m => if m.tap = false ∧ m.p1 = 0 ∧ m.ctl = 0 then mk i to else .bind (mk i to) (entE m)
  | .destroy i => .destroy i
  | .create _ n => tok n
  | .skip _ _ => .book (fun g => g) id_book
  | .act i k => .gen (actF i k) (fun g => g) (actF_kept i k) id_book

/-- n copies of an instruction -/
def rep (e : EffI) : Nat → EffI
  | 0 => .book (fun g => g) id_book
  | n + 1 => .seq e (rep e n)

/-! ## the events of the instructions -/

def zoneOf (g : Game) (i : Nat) : Option Zone := (g.objs.find? (·.p.id == i)).map (·.zone)

def evMove (t : Nat) (z : Zone) (g : Game) : Option REv := (zoneOf g t).map fun fr => .move t fr z {}

def evFirst (q : GO → Bool) (z : Zone) (g : Game) : Option REv :=
  (g.objs.find? (fun o => o.zone != .stack && (nbfx z o && q o))).map fun o => .move o.p.id o.zone z {}

/-- every instruction of an effect that is an event, wrapped by the one step -/
def replT : EffI → EffI
  | .prims src ps => ps.foldr (fun q acc => .seq (evT (fun _ => some (.prim src q)) (dkG (fun i z => .move i z) (fun _ => .prims src [])) (.prims src [q])) acc) (.prims src [])
  | .draw pl => evT (fun _ => some (.draw pl)) (dkG (fun i z => .move i z) (fun _ => .draw pl)) (.draw pl)
  | .leave t z => evT (evMove t z) (dkG (fun i z => .leave i z) (fun _ => .leave t z)) (.leave t z)
  | .move t z => evT (evMove t z) (dkG (fun i z => .move i z) (fun _ => .move t z)) (.move t z)
  | .first q z => evT (evFirst q z) (dkG (fun i z => .move i z) (fun _ => .first q z)) (.first q z)
  | .destroy t rz => evT (fun g => (findBf g t).bind fun o => if o.p.has SB.Flag.indestr then none else some (.destroy t))
      (dkG (fun i z => .destroy i (fun _ => z)) (fun _ => .destroy t rz)) (.destroy t rz)
  | .sacrifice t rz => evT (fun g => (findBf g t).map fun o => .move t .battlefield (finAfter o (rz .graveyard)) {})
      (dkG (fun i z => .sacrifice i (fun _ => z)) (fun _ => .sacrifice t rz)) (.sacrifice t rz)
  | .token p => evT (fun _ => some (.create p.ctrl 1)) (dkG (fun i z => .move i z) (rep (.token p))) (.token p)
  | .tokenOf pk => evT (fun g => (pk g).map fun p => .create p.ctrl 1) (dkG (fun i z => .move i z) (rep (.tokenOf pk))) (.tokenOf pk)
  | .putOnto t h => evT (evMove t .battlefield) (dkG (fun i z => if z = .battlefield then .putOnto i h else .move i z) (fun _ => .putOnto t h)) (.putOnto t h)
  | .putOntoC t => evT (evMove t .battlefield) (dkG (fun i z => if z = .battlefield then .putOntoC i else .move i z) (fun _ => .putOntoC t)) (.putOntoC t)
  | .fromOut pl q z => evT (fun g => (pickOut pl (fun c => nbf z c && q c) g.outside).map fun r => .move r.1.p.id .outside z {})
      (dkG (fun i z' => .fromOut pl (fun c => q c && c.p.id == i) z') (fun _ => .fromOut pl q z)) (.fromOut pl q z)
  | .seq a b => .seq (replT a) (replT b)
  | .under e pl => .under (replT e) pl
  | .bind e k => .bind (replT e) (fun n => replT (k n))
  | .choose pl k imp d n fe o => .choose pl k imp d n fe (fun i => replT (o i))
  | .look r k => .look r (fun i => replT (k i))
  | e => e

/-- 504.1 / 614.11 (core item 2): the draw step's draw. Card data "instead of drawing" (RCtx.drawR) as before;
otherwise, when a row of the game applies to the draw, it is the effect draw through the one step (replT);
otherwise none (the draw step's own draw, GameValidStackP7.drawC) -/
def drawWith (d : Game → Nat → Option EffI) (g : Game) (ap : Nat) : Option EffI :=
  match d g ap with
  | some e => some e
  | none => if (rows g).any (·.applies (.draw ap)) then some (replT (.draw ap)) else none

/-- with no card-data replacement and no applicable row, the draw step draws as before -/
theorem drawWith_none (d : Game → Nat → Option EffI) (g : Game) (ap : Nat) (hd : d g ap = none)
    (h : ∀ r ∈ rows g, r.applies (.draw ap) = false) : drawWith d g ap = none := by
  unfold drawWith; rw [hd]; simp only
  rw [if_neg]; simp only [List.any_eq_true, not_exists, not_and]; intro r hr; simp [h r hr]

/-- what drawWith hands the loop is the card data's or the one step's draw -/
theorem drawWith_cases (d : Game → Nat → Option EffI) (g : Game) (ap : Nat) (e : EffI) (h : drawWith d g ap = some e) :
    d g ap = some e ∨ e = replT (.draw ap) := by
  unfold drawWith at h; split at h
  · rename_i e' he; exact .inl (he.trans h)
  · split at h
    · exact .inr (Option.some.inj h).symm
    · cases h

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

/-- 614.10 / 500.11: a step of player pl is skipped when the one step on the game's rows replaces it by nothing
(one-shot "skip your next ..." rows included: the step advance writes them back, skipWb) -/
def skipNow (g : Game) (pl : Nat) (st : Step) : Bool :=
  (replG g (.skip pl (stepCode st))).isNone

/-- 614.10a: the write-back of a skipped step (a one-shot "skip your next ..." row is used up; the next one
waits for the next occurrence) -/
def skipWb (g : Game) (pl : Nat) (st : Step) : Game :=
  { g with ext := (wbG (traceG g (.skip pl (stepCode st))) g).ext }

end CR.ReplGame

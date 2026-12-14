import CR.GameValidP3
/-!
# W1 K11: copy effects on permanents (layer 1, 613.2 / 707) on the machine

A copy effect is an `EffI.gen` (`copyE t src exc`): permanent t gets the copiable values of object src
(its characteristics record: name, mana cost data, colour, types, subtypes, supertypes, rules text as
keyword bits/parameters, P/T, loyalty/defense printed values) as modified by the copy effect's
exceptions `exc` (707.9: a function of src's values and t's own, so it can modify, omit or keep a value), written with `wear`, which keeps everything that is not a copiable value
(id, controller, attachment, timestamp, damage, tapped, counters, designations: 707.2, 613.2c).
The W1 hub field GO.cvo remembers t's own values; the battlefield mover restores them when t leaves
(400.7: the new object is not a copy). Quantified over every game, objects and exception function.
-/
namespace CR.CovW1_K11
open CR CR.Gm CR.GameValid

def cpH (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) (o : GO) : GO :=
  if o.p.id == t && onBf o then
    match objById g src with
    | some s => { o with cvo := some (o.cvo.getD o.p), p := wear (exc (cvKey s (l1k g s)) o.p) o.p }
    | none => o
  else o

theorem cpH_kept (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) : Kept (cpH t src exc g) := fun o => by
  unfold cpH; split
  · split
    · exact ⟨by simp [wear], rfl, rfl, rfl, by simp [wear]⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem id_book : BookOnly (fun g => g) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- "t becomes a copy of src, except exc" (707.2, 707.9) -/
def copyE (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) : EffI := .gen (cpH t src exc) (fun g => g) (cpH_kept t src exc) id_book

/-- SCHEMA (613.2a, 613.2c, 707.2a, 707.2c, 707.9, 707.9b, 707.9c, 707.9d): after the copy effect, the
permanent's copiable values are exactly src's copiable values (as they are when the effect applies)
after the exceptions exc; every non-copiable value of t (id, controller, attachment, timestamp,
damage, tapped status, counters, designations) is t's own -/
theorem copy_values (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) (o s : GO) (ho : o ∈ g.objs)
    (hi : o.p.id = t) (hb : onBf o = true) (hs : objById g src = some s) :
    ∃ x ∈ ((copyE t src exc).run g).objs, x.p = wear (exc (cvKey s (l1k g s)) o.p) o.p ∧ x.cvo = some (o.cvo.getD o.p) ∧ x.zone = o.zone :=
  ⟨cpH t src exc g o, List.mem_map_of_mem ho, by simp [cpH, hi, hb, hs], by simp [cpH, hi, hb, hs], by simp [cpH, hi, hb, hs]⟩

/-- the copiable fields copied, the status fields kept: the content of `wear` (707.2, 613.2c) -/
theorem wear_fields (f p : SB.Perm) :
    (wear f p).name = f.name ∧ (wear f p).color = f.color ∧ (wear f p).ctype = f.ctype ∧ (wear f p).subs = f.subs ∧
    (wear f p).sup = f.sup ∧ (wear f p).legend = f.legend ∧ (wear f p).kwp = f.kwp ∧ (wear f p).tough = f.tough ∧
    (wear f p).power = f.power ∧ (wear f p).tyP = f.tyP ∧
    (wear f p).id = p.id ∧ (wear f p).ctrl = p.ctrl ∧ (wear f p).attached = p.attached ∧ (wear f p).ts = p.ts ∧
    (wear f p).damage = p.damage ∧ (wear f p).tapped = p.tapped ∧ (wear f p).plus = p.plus ∧
    (wear f p).minus = p.minus ∧ (wear f p).ctrs = p.ctrs ∧ (wear f p).des = p.des := by
  simp [wear]

/-- 701.54b / 707.2: a designation (Ring-bearer, monstrous, ...) is not a copiable value: the copy keeps
its own designations and does not get src's -/
theorem copy_keeps_des (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) (o s : GO) (ho : o ∈ g.objs)
    (hi : o.p.id = t) (hb : onBf o = true) (hs : objById g src = some s) :
    ∃ x ∈ ((copyE t src exc).run g).objs, x.p.des = o.p.des ∧ x.p.id = o.p.id := by
  obtain ⟨x, hx, h1, -, -⟩ := copy_values t src exc g o s ho hi hb hs
  exact ⟨x, hx, by rw [h1]; simp [wear], by rw [h1]; simp [wear]⟩


/-- 707.8: copying a double-faced (or any multi-face) permanent uses the values of the face now up (its
record p) through layer 1 (707.2: copiable values only, l1k: copy effects and face-down applied, no other
effects), not the card's normal set: the copy has src's copiable name, type keys, colour, and the key of its printed P/T
(or its set P/T value) -/
theorem copy_face_up (t src : Nat) (g : Game) (o s : GO) (ho : o ∈ g.objs)
    (hi : o.p.id = t) (hb : onBf o = true) (hs : objById g src = some s) :
    ∃ x ∈ ((copyE t src (fun a _ => a)).run g).objs, x.p.name = (l1k g s).name ∧ x.p.tyP = (l1k g s).tyP ∧ x.p.color = (l1k g s).color ∧
      x.p.pk = some ((l1k g s).pk.getD s.p.id) ∧ x.p.cpt = (l1k g s).cpt := by
  obtain ⟨x, hx, h1, -, -⟩ := copy_values t src (fun a _ => a) g o s ho hi hb hs
  exact ⟨x, hx, by rw [h1]; simp [wear, cvKey], by rw [h1]; simp [wear, cvKey], by rw [h1]; simp [wear, cvKey], by rw [h1]; simp [wear, cvKey], by rw [h1]; simp [wear, cvKey]⟩
/-- 707.4: a permanent that copies something else while staying on the battlefield does not change
zones: no zone event, no new object, same ids -/
theorem copy_no_zone_change (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) :
    ((copyE t src exc).run g).evs = g.evs ∧ ((copyE t src exc).run g).fresh = g.fresh ∧
      ((copyE t src exc).run g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) :=
  ⟨rfl, rfl, genRun_idz _ _ (cpH_kept t src exc) g⟩

/-- 707.4 (copy again): copying a second object keeps the ORIGINAL own values in cvo -/
theorem recopy_keeps_original (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) (o s : GO) (c : SB.Perm)
    (ho : o ∈ g.objs) (hi : o.p.id = t) (hb : onBf o = true) (hs : objById g src = some s) (hc : o.cvo = some c) :
    ∃ x ∈ ((copyE t src exc).run g).objs, x.cvo = some c := by
  obtain ⟨x, hx, -, h2, -⟩ := copy_values t src exc g o s ho hi hb hs
  exact ⟨x, hx, by rw [h2, hc]; rfl⟩

/-- 400.7 + 707: a copy that leaves the battlefield is a new object with its own values again (GO.cvo),
and it is no longer a copy -/
theorem copy_ends_on_leave (g : Game) (t : Nat) (z : Zone) (o : GO) (c : SB.Perm) (hf : findBf g t = some o)
    (hc : o.cvo = some c) (hn : o.nrm = none) :
    ∃ x ∈ (moveBf g t z).objs, x.p.id = g.fresh ∧ x.p.name = c.name ∧ x.p.color = c.color ∧ x.p.ctype = c.ctype ∧
      x.p.subs = c.subs ∧ x.p.kwp = c.kwp ∧ x.cvo = none :=
  ⟨{ o with zone := z, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o z, ts := g.fresh }).reborn }, by simp [moveBf, hf], by simp, by simp [leaveP, nrmP, hc, hn, wear], by simp [leaveP, nrmP, hc, hn, wear],
    by simp [leaveP, nrmP, hc, hn, wear], by simp [leaveP, nrmP, hc, hn, wear], by simp [leaveP, nrmP, hc, hn, wear], rfl⟩

end CR.CovW1_K11

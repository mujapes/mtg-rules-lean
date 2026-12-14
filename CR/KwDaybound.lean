import CR.TransformLoop
import CR.DayNightPrev
/-!
# 702.145 daybound / nightbound on the real Game (R32) — a LEAF

Day/night is the loop's `FC.dn : Option DN` (none = neither, 732); the face up is Game.tback
(TransformLoop.backUp). Card data: `db o` (the front face has daybound), `nb o` (the back face has
nightbound). The immediate actions of 702.145c/f and the becoming-day/night of 702.145d/g are
functions on (dn, Game); the transforms are TransformLoop.turnOverG (bookkeeping only, so as an
effect every loop invariant holds: dnFlip_book).

* 702.145d: a daybound permanent and neither day nor night: it becomes day (dn_db)
* 702.145g: a nightbound permanent, neither, and no daybound permanent: it becomes night (dn_nb);
  with a daybound permanent around, day wins (dn_db first)
* 702.145c: at night, every front-face-up daybound permanent is transformed (flip_night)
* 702.145f: at day, every back-face-up nightbound permanent is transformed (flip_day)
* 702.145b/e: these are the only transforms of such permanents by these rules; nothing else
  changes (dnFlip_book); permanents not concerned keep their face (flip_other)
-/
namespace CR.KwDaybound
open CR CR.Gm CR.GameValid CR.TransformLoop CR.DayNightPrev

/-- 702.145d/g: the day/night after the immediate check (none = neither) -/
def becomes (db nb : GO → Bool) (g : Game) (dn : Option DN) : Option DN :=
  match dn with
  | some d => some d
  | none =>
    if g.objs.any (fun o => onBf o && db o) then some .day
    else if g.objs.any (fun o => onBf o && nb o) then some .night
    else none

/-- 702.145c/f: the permanents to transform now -/
def toFlip (db nb : GO → Bool) (g : Game) (dn : Option DN) : List Nat :=
  (g.objs.filter fun o => onBf o &&
    ((dn == some .night && db o && !backUp g o.p.id) || (dn == some .day && nb o && backUp g o.p.id))).map (·.p.id)

/-- 702.145c/f: transform them (each once, simultaneously read from the state before) -/
def dnFlip (db nb : GO → Bool) (dn : Option DN) (g : Game) : Game :=
  ((toFlip db nb g dn).filter (fun i => faceTurnPermitted g i)).foldl (fun h i => turnOverG true h i) g

theorem foldl_book : ∀ (l : List Nat) (g : Game), (l.foldl (fun h i => turnOverG true h i) g).objs = g.objs ∧
    (l.foldl (fun h i => turnOverG true h i) g).fresh = g.fresh ∧ (l.foldl (fun h i => turnOverG true h i) g).pls = g.pls ∧
    (l.foldl (fun h i => turnOverG true h i) g).outside = g.outside ∧ ((l.foldl (fun h i => turnOverG true h i) g).ctleffs, (l.foldl (fun h i => turnOverG true h i) g).team, (l.foldl (fun h i => turnOverG true h i) g).tshare, (l.foldl (fun h i => turnOverG true h i) g).emp) = (g.ctleffs, g.team, g.tshare, g.emp)
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | i :: l, g => by
    have a := turnOverG_book (fun _ _ => true) i g
    have b := foldl_book l (turnOverG true g i)
    exact ⟨b.1.trans a.1, b.2.1.trans (turnOverG_fresh true g i), b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩

/-- THEOREM: the immediate transforms are bookkeeping only (an EffI.gen / book effect of the loop) -/
theorem dnFlip_book (db nb dn) : BookOnly (dnFlip db nb dn) := fun g =>
  let h := foldl_book ((toFlip db nb g dn).filter (fun i => faceTurnPermitted g i)) g
  ⟨h.1, Nat.le_of_eq h.2.1.symm, h.2.2⟩

def dnE (db nb : GO → Bool) (dn : Option DN) : EffI := .book (dnFlip db nb dn) (dnFlip_book db nb dn)

/-- THEOREM (702.145d): a daybound permanent and neither: it becomes day -/
theorem dn_db (db nb) (g : Game) (h : g.objs.any (fun o => onBf o && db o) = true) : becomes db nb g none = some .day := by
  simp [becomes, h]

/-- THEOREM (702.145g): nightbound, neither, no daybound: it becomes night -/
theorem dn_nb (db nb) (g : Game) (h0 : g.objs.any (fun o => onBf o && db o) = false)
    (h : g.objs.any (fun o => onBf o && nb o) = true) : becomes db nb g none = some .night := by
  simp [becomes, h0, h]

/-- THEOREM (732): once day or night, the check never makes it neither -/
theorem becomes_keeps (db nb) (g : Game) (d : DN) : becomes db nb g (some d) = some d := rfl

/-- THEOREM (702.145c): at night, a front-face-up daybound permanent is among those transformed -/
theorem flip_night (db nb) (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true) (hd : db o = true)
    (hf : backUp g o.p.id = false) : o.p.id ∈ toFlip db nb g (some .night) := by
  simp only [toFlip, List.mem_map, List.mem_filter]
  exact ⟨o, ⟨ho, by simp [hb, hd, hf]⟩, rfl⟩

/-- THEOREM (702.145f): at day, a back-face-up nightbound permanent is among those transformed -/
theorem flip_day (db nb) (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true) (hn : nb o = true)
    (hf : backUp g o.p.id = true) : o.p.id ∈ toFlip db nb g (some .day) := by
  simp only [toFlip, List.mem_map, List.mem_filter]
  exact ⟨o, ⟨ho, by simp [hb, hn, hf]⟩, rfl⟩

/-- THEOREM (702.145b/e): neither day nor night, nothing transforms by these rules -/
theorem flip_neither (db nb) (g : Game) : toFlip db nb g none = [] := by
  simp [toFlip]

/-- THEOREM: a permanent with neither ability is never transformed by them -/
theorem flip_other (db nb) (g : Game) (dn) (o : GO) (ho : o ∈ g.objs) (hd : db o = false) (hn : nb o = false)
    (hu : ∀ o' ∈ g.objs, o'.p.id = o.p.id → o' = o) : o.p.id ∉ toFlip db nb g dn := by
  simp only [toFlip, List.mem_map, List.mem_filter, not_exists, not_and]
  intro o' ho' he
  have := hu o' ho'.1 he; subst this
  simp [hd, hn] at ho'

end CR.KwDaybound

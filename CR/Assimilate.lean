import CR.TypedGame
import CR.GameTurn
/-!
# GAPS 135: 701.72a assimilate as two indefinite continuous effects
"To assimilate a permanent, gain control of it and put a +1/+1 counter on it. It becomes a Borg
artifact creature." No layer or duration is stated, so (611.2a, own call in HOLES-FILLED.md):

* layer 2 (613.1b): the core `EffI.control`, which now also records `(t, pl, .game)` in
  `Game.ctleffs`, the game's control-changing effects in timestamp order;
* a +1/+1 counter (122.1);
* layer 4 (613.1d): the core `EffI.typeC` with duration "game" (not eot): it is also an artifact
  and a creature, LOSES ITS OTHER CREATURE TYPES and is a Borg; other card types, supertypes and
  subtypes stay (Gatherer ruling: an assimilated Dryad Arbor is an Artifact Land Creature -
  Forest Borg). The general "removes subtypes first" part is `TEff.drop`.

Both last as long as the object exists: leaving the battlefield gives a new object id (400.7),
so the records (keyed by id) no longer apply. Every whole-game theorem covers `assim`: it is
built only from core constructors.
-/
namespace CR.Assimilate
open CR CR.Gm CR.GameValid CR.SB

/-- 611.2: a duration still running in g (.eot ones are removed at cleanup) -/
def DDur.on (g : Game) : DDur → Bool
  | .while c => c g.objs g.pls
  | _ => true

/-- 613.1b + 613.7: layer 2 read from the game's control effects: the latest running one for o,
else o's own controller -/
def ctlL (g : Game) (o : GO) : Nat :=
  ((g.ctleffs.filter (fun e => e.1 == o.p.id && DDur.on g e.2.2)).getLast?.map (·.2.1)).getD o.p.ctrl

/-- the creature subtypes (by 205.3 typeOf) -/
def creSub (typeOf : Nat → Option Nat) (st : Nat) : Bool := typeOf st == some CT.creature

/-- 701.72a: player pl assimilates permanent t (source src); `borg` = the Borg subtype id -/
def assim (typeOf : Nat → Option Nat) (borg src t pl : Nat) : EffI :=
  .seq (.control t pl)
    (.seq (.prims src [.plus t 1])
      (.typeC t false (2 ^ CT.artifact) true [borg] false none (creSub typeOf)))

/-- the layer-4 record assimilate adds -/
def assimTE (typeOf : Nat → Option Nat) (borg t : Nat) : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool) :=
  (t, false, 2 ^ CT.artifact, true, [borg], false, creSub typeOf)

theorem prim_effs (src) (g : Game) (p : Prim) : (prim src g p).ctleffs = g.ctleffs ∧ (prim src g p).teffs = g.teffs := by
  cases p <;> simp only [prim] <;> split <;> exact ⟨rfl, rfl⟩

theorem runPrims_effs (src) (ps : List Prim) : ∀ g : Game, (runPrims src g ps).ctleffs = g.ctleffs ∧ (runPrims src g ps).teffs = g.teffs := by
  induction ps with
  | nil => intro g; exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    intro g
    have h1 := ih (prim src g p); have h2 := prim_effs src g p
    exact ⟨(h1.1.trans h2.1), (h1.2.trans h2.2)⟩

/-- THEOREM (what assimilate records): exactly one layer-2 entry (duration game) and one layer-4
entry (not until end of turn) -/
theorem assim_records (typeOf borg src t pl) (g : Game) :
    ((assim typeOf borg src t pl).run g).ctleffs = g.ctleffs ++ [(t, pl, .game)] ∧
    ((assim typeOf borg src t pl).run g).teffs = g.teffs ++ [assimTE typeOf borg t] := by
  have h := runPrims_effs src [.plus t 1] ((EffI.control t pl).run g)
  simp only [assim, EffI.run] at h ⊢
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-! ## layer 2 -/

theorem ctlL_last (g : Game) (o : GO) (pre post : List (Nat × Nat × DDur)) (pl : Nat) (d : DDur)
    (hc : g.ctleffs = pre ++ [(o.p.id, pl, d)] ++ post) (hd : DDur.on g d = true)
    (hp : ∀ e ∈ post, e.1 ≠ o.p.id) : ctlL g o = pl := by
  have : post.filter (fun e => e.1 == o.p.id && DDur.on g e.2.2) = [] :=
    List.filter_eq_nil_iff.2 (fun e he => by simp [hp e he])
  simp [ctlL, hc, List.filter_append, this, hd]

/-- THEOREM (701.72a + 611.2a): in EVERY later state whose control records extend these with
effects on other objects only (o keeps its id = it stayed on the battlefield, 400.7), o is
controlled by the assimilator -/
theorem assim_controls (typeOf borg src pl) (g g' : Game) (o : GO) (post : List (Nat × Nat × DDur))
    (hc : g'.ctleffs = ((assim typeOf borg src o.p.id pl).run g).ctleffs ++ post)
    (hp : ∀ e ∈ post, e.1 ≠ o.p.id) : ctlL g' o = pl := by
  rw [(assim_records typeOf borg src o.p.id pl g).1] at hc
  exact ctlL_last g' o g.ctleffs post pl .game hc rfl hp

/-- THEOREM (613.7 timestamps): a later control effect on o overrides assimilate (or any
earlier one) while its duration runs -/
theorem later_control_wins (g : Game) (o : GO) (pl : Nat) (d : DDur) (hd : DDur.on { g with ctleffs := g.ctleffs ++ [(o.p.id, pl, d)] } d = true) :
    ctlL { g with ctleffs := g.ctleffs ++ [(o.p.id, pl, d)] } o = pl :=
  ctlL_last _ o g.ctleffs [] pl d (by simp) hd (by simp)

/-- THEOREM (613.7 via the core effect): a later `EffI.control` on o, e.g. after assimilate,
decides o's controller -/
theorem control_overrides (g : Game) (o : GO) (pl : Nat) : ctlL ((EffI.control o.p.id pl).run g) o = pl :=
  ctlL_last _ o g.ctleffs [] pl .game (by simp [EffI.run]) rfl (by simp)

/-- cleanup (514.2) leaves control records alone (duration game never ends there) -/
theorem cleanup_ctl (g : Game) : (cleanupG g).ctleffs = g.ctleffs := rfl

/-! ## layer 4 -/

theorem tyD_tail (base) (pre post : List TEff) (e : TEff) (g : Game) (o : GO) (he : e.id = o.p.id)
    (hp : ∀ x ∈ post, x.id ≠ o.p.id) :
    tyD base (pre ++ [e] ++ post) g o = applyT e (tyD base pre g o) := by
  simp only [tyD, List.foldl_append, List.foldl_cons, List.foldl_nil, he, if_true]
  generalize applyT e _ = v
  induction post generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, if_neg (hp x (by simp))]
    exact ih (fun y hy => hp y (by simp [hy])) v

/-- THEOREM (701.72a + ruling): while no later type effect names o, o is an artifact creature
whose only creature subtype from before is gone: its subtypes are the earlier ones that are not
creature types, then Borg -/
theorem assim_types (typeOf borg base) (g' : Game) (o : GO) (pre post : List _)
    (ht : g'.teffs = pre ++ [assimTE typeOf borg o.p.id] ++ post)
    (hp : ∀ x ∈ post, x.1 ≠ o.p.id) :
    let v := tyG base g' o
    let w := tyD base (pre.map teOf) g' o
    v.ctype = w.ctype ||| 2 ^ CT.artifact ∧ v.cre = true ∧
    v.subs = w.subs.filter (fun x => !creSub typeOf x) ++ [borg] := by
  simp only [tyG, ht, List.map_append, List.map_cons, List.map_nil]
  rw [tyD_tail base _ _ _ _ _ rfl (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hp y hy)]
  simp [applyT, teOf, assimTE]

theorem assim_borg (typeOf borg base) (g' : Game) (o : GO) (pre post : List _)
    (ht : g'.teffs = pre ++ [assimTE typeOf borg o.p.id] ++ post)
    (hp : ∀ x ∈ post, x.1 ≠ o.p.id) :
    borg ∈ (tyG base g' o).subs ∧ (tyG base g' o).cre = true ∧ (tyG base g' o).ctype.testBit CT.artifact = true := by
  obtain ⟨h1, h2, h3⟩ := assim_types typeOf borg base g' o pre post ht hp
  refine ⟨by rw [h3]; simp, h2, ?_⟩
  rw [h1, Nat.testBit_or]; simp [Nat.testBit_two_pow_self]

/-- THEOREM (611.2a: no end at cleanup): cleanup keeps the assimilate layout, so the type facts
hold in every later turn too -/
theorem cleanup_keeps_assim (typeOf borg t) (g : Game) (pre post : List _)
    (ht : g.teffs = pre ++ [assimTE typeOf borg t] ++ post) (hp : ∀ x ∈ post, x.1 ≠ t) :
    ∃ pre' post', (cleanupG g).teffs = pre' ++ [assimTE typeOf borg t] ++ post' ∧ ∀ x ∈ post', x.1 ≠ t := by
  refine ⟨pre.filter (fun t => !t.2.2.2.2.2.1), post.filter (fun t => !t.2.2.2.2.2.1), ?_, ?_⟩
  · simp [cleanupG, ht, List.filter_append, assimTE]
  · intro x hx; exact hp x ((List.mem_filter.1 hx).1)

/-- THEOREM: right after assimilate, both facts hold -/
theorem assim_now (typeOf borg base src pl) (g : Game) (o : GO) :
    ctlL ((assim typeOf borg src o.p.id pl).run g) o = pl ∧
    borg ∈ (tyG base ((assim typeOf borg src o.p.id pl).run g) o).subs ∧
    (tyG base ((assim typeOf borg src o.p.id pl).run g) o).cre = true :=
  ⟨assim_controls typeOf borg src pl g _ o [] (by simp) (by simp),
   (assim_borg typeOf borg base _ o g.teffs [] (by simp [(assim_records typeOf borg src o.p.id pl g).2]) (by simp)).1,
   (assim_borg typeOf borg base _ o g.teffs [] (by simp [(assim_records typeOf borg src o.p.id pl g).2]) (by simp)).2.1⟩

end CR.Assimilate

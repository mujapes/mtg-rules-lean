import CR.GameValidP3
import CR.ActEv
/-!
# W1 K25/K10: library arrangement on the machine (EffI.arrange): scry, fateseal, surveil

`EffI.arrange pl q top key` (W1 hub): pl's library cards with property q go on top (top = true)
or to the bottom of that library, in the order the deciding player chose (key, lower first), without a zone move. The statements about keeping object identities below apply to hidden libraries.
Schema: the library after an arrangement is (chosen cards in the chosen order) ++ (the other library
cards in their old order) for "on top", and the mirror for "on the bottom".
Scry N (701.22a) / fateseal N (701.29a) = freeze the ids of the top N cards (EffI.look reads them one by
one as the effect resolves), then two arrangements; surveil N (701.25a) = the same with the chosen
cards moved to the graveyard. Quantified over every game, player, N and choice; no card names.
-/
namespace CR.CovW1_K25
open CR CR.Gm CR.GameValid

/-- pl's library, top first -/
def lib (g : Game) (pl : Nat) : List GO := g.objs.filter (isZ .library pl)

theorem filter_sorted_all {l : List GO} (p : GO → Bool) (le : GO → GO → Bool) (h : ∀ x ∈ l, p x = true) :
    (l.mergeSort le).filter p = l.mergeSort le :=
  List.filter_eq_self.mpr (fun x hx => h x (List.mem_mergeSort.mp hx))

theorem sel_lib (g : Game) (pl : Nat) (q : GO → Bool) (key : Nat → Nat) :
    (arrSel g pl q key).filter (isZ .library pl) = arrSel g pl q key := by
  unfold arrSel
  apply filter_sorted_all
  intro x hx; simp only [List.mem_filter, Bool.and_eq_true] at hx; exact hx.2.1

theorem rest_lib (g : Game) (pl : Nat) (q : GO → Bool) :
    (g.objs.filter (fun o => !(isZ .library pl o && q o))).filter (isZ .library pl) = (lib g pl).filter (fun o => !q o) := by
  unfold lib; rw [List.filter_filter, List.filter_filter]
  congr 1; funext o; cases isZ .library pl o <;> cases q o <;> rfl

/-- SCHEMA (arrangement on top): pl's library afterwards = the chosen cards in the chosen order, then
the rest of that library in its old order -/
theorem arrange_top (g : Game) (pl : Nat) (q : Game → GO → Bool) (key : Game → Nat → Nat) (hidden : NoPublicLibrary g) :
    lib ((EffI.arrange pl q true key).run g) pl = arrSel g pl (q g) (key g) ++ (lib g pl).filter (fun o => !q g o) := by
  rw [arrange_private g pl q true key hidden]
  show (arrObjs g pl (q g) true (key g)).filter (isZ .library pl) = _
  simp only [arrObjs, if_true, List.filter_append, sel_lib, rest_lib]

/-- SCHEMA (arrangement on the bottom): the rest in its old order, then the chosen cards in the chosen order -/
theorem arrange_bottom (g : Game) (pl : Nat) (q : Game → GO → Bool) (key : Game → Nat → Nat) (hidden : NoPublicLibrary g) :
    lib ((EffI.arrange pl q false key).run g) pl = (lib g pl).filter (fun o => !q g o) ++ arrSel g pl (q g) (key g) := by
  rw [arrange_private g pl q false key hidden]
  show (arrObjs g pl (q g) false (key g)).filter (isZ .library pl) = _
  simp only [arrObjs, Bool.false_eq_true, if_false, List.filter_append, sel_lib, rest_lib]

/-- an arrangement moves nothing between zones: same objects (a permutation), no new ids, no events -/
theorem arrange_same_objects (g : Game) (pl : Nat) (q : Game → GO → Bool) (tp : Bool) (key : Game → Nat → Nat) (hidden : NoPublicLibrary g) :
    ((EffI.arrange pl q tp key).run g).objs.Perm g.objs ∧ ((EffI.arrange pl q tp key).run g).fresh = g.fresh ∧
      ((EffI.arrange pl q tp key).run g).evs = g.evs := by
  rw [arrange_private g pl q tp key hidden]
  exact ⟨arrObjs_perm g pl (q g) tp (key g), rfl, rfl⟩

/-! ## scry / fateseal: freeze the top N, put the kept ones on top, the others on the bottom -/

/-- the id of the i-th card from the top of pl's library (0 = top; none: 0) -/
def nthId (g : Game) (pl i : Nat) : Nat := ((lib g pl)[i]?.map (·.p.id)).getD 0

/-- read the ids of the top n cards (one EffI.look each, before anything moves), then go on with k -/
def freeze (pl : Nat) : Nat → List Nat → (List Nat → EffI) → EffI
  | 0, acc, k => k acc
  | n + 1, acc, k => .look (fun g => nthId g pl acc.length) (fun i => freeze pl n (acc ++ [i]) k)

/-- 701.22a scry n by player `who` on library of `pl` (fateseal 701.29a: pl an opponent): of the looked-at
cards, those with bot (who's choice) go to the bottom in who's order key, the others on top in that order;
W3 (701.22d/701.22b): then the scry event [10, pl, n] is logged (none for scry 0) -/
def scryE (pl n : Nat) (bot : Nat → Bool) (key : Game → Nat → Nat) : EffI :=
  .seq (freeze pl n [] fun ids =>
    .seq (.arrange pl (fun _ o => ids.contains o.p.id && !bot o.p.id) true key)
         (.arrange pl (fun _ o => ids.contains o.p.id && bot o.p.id) false key)) (ActEv.actEv 10 pl n)

theorem freeze_run (pl : Nat) (k : List Nat → EffI) (g : Game) :
    ∀ (n : Nat) (acc : List Nat), ∃ ids, (freeze pl n acc k).run g = (k ids).run g
  | 0, acc => ⟨acc, rfl⟩
  | n + 1, acc => by
    obtain ⟨ids, h⟩ := freeze_run pl k g n (acc ++ [nthId g pl acc.length])
    exact ⟨ids, h⟩

/-- SCHEMA (701.22a scry, 701.29a fateseal): after the scry, the library of pl is: the looked-at cards
kept on top, in the chosen order; then every card not looked at, in its old order; then the looked-at
cards put on the bottom, in the chosen order. Same objects throughout (no zone change, 400.7 n/a);
W3: the scry event comes last (ActEv) -/
theorem scry_shape (pl n : Nat) (bot : Nat → Bool) (key : Game → Nat → Nat) (g : Game) (hidden : NoPublicLibrary g) :
    ∃ ids : List Nat, ∃ g1 : Game,
      g1 = (EffI.arrange pl (fun _ o => ids.contains o.p.id && !bot o.p.id) true key).run g ∧
      (scryE pl n bot key).run g = (ActEv.actEv 10 pl n).run ((EffI.arrange pl (fun _ o => ids.contains o.p.id && bot o.p.id) false key).run g1) ∧
      lib g1 pl = arrSel g pl (fun o => ids.contains o.p.id && !bot o.p.id) (key g) ++
                    (lib g pl).filter (fun o => !(ids.contains o.p.id && !bot o.p.id)) ∧
      lib ((scryE pl n bot key).run g) pl = (lib g1 pl).filter (fun o => !(ids.contains o.p.id && bot o.p.id)) ++
                    arrSel g1 pl (fun o => ids.contains o.p.id && bot o.p.id) (key g1) := by
  obtain ⟨ids, h⟩ := freeze_run pl (fun ids => .seq (.arrange pl (fun _ o => ids.contains o.p.id && !bot o.p.id) true key)
         (.arrange pl (fun _ o => ids.contains o.p.id && bot o.p.id) false key)) g n []
  have hr : (scryE pl n bot key).run g = (ActEv.actEv 10 pl n).run ((EffI.arrange pl (fun _ o => ids.contains o.p.id && bot o.p.id) false key).run
      ((EffI.arrange pl (fun _ o => ids.contains o.p.id && !bot o.p.id) true key).run g)) := by
    show (ActEv.actEv 10 pl n).run ((freeze pl n [] _).run g) = _
    rw [h]; rfl
  refine ⟨ids, _, rfl, hr, arrange_top g pl _ key hidden, ?_⟩
  rw [hr]
  show (((ActEv.actEv 10 pl n).run _).objs).filter (isZ .library pl) = _
  rw [(ActEv.actEv_objs 10 pl n _).1]
  apply arrange_bottom
  rw [arrange_private g pl _ true key hidden]
  exact noPublicLibrary_permutation _ _ (arrObjs_perm _ _ _ _ _) hidden

/-- 701.22a/701.29a: scrying moves no card between zones and creates no object -/
theorem scry_same_objects (pl n : Nat) (bot : Nat → Bool) (key : Game → Nat → Nat) (g : Game) (hidden : NoPublicLibrary g) :
    ((scryE pl n bot key).run g).objs.Perm g.objs ∧ ((scryE pl n bot key).run g).fresh = g.fresh := by
  obtain ⟨ids, g1, hg1, hr, _⟩ := scry_shape pl n bot key g hidden
  subst hg1
  rw [hr, (ActEv.actEv_objs 10 pl n _).1, (ActEv.actEv_objs 10 pl n _).2]
  have stillHidden : NoPublicLibrary ((EffI.arrange pl (fun _ o => ids.contains o.p.id && !bot o.p.id) true key).run g) := by
    rw [arrange_private g pl _ true key hidden]
    exact noPublicLibrary_permutation _ _ (arrObjs_perm _ _ _ _ _) hidden
  have a1 := arrange_same_objects g pl (fun _ o => ids.contains o.p.id && !bot o.p.id) true key hidden
  have a2 := arrange_same_objects ((EffI.arrange pl (fun _ o => ids.contains o.p.id && !bot o.p.id) true key).run g)
    pl (fun _ o => ids.contains o.p.id && bot o.p.id) false key stillHidden
  exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1⟩

end CR.CovW1_K25

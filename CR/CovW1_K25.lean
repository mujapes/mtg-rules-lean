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

/-- The top card exposed by a continuous effect. The other viewer prevents
a permission granted only to the library owner from counting as exposure. -/
def exposedTopId (g : Game) (owner : Nat) : Option Nat :=
  ((Visibility.observedTop g (owner + 1) owner).filter (fun o => !downNow g o.p.id)).map (·.p.id)

/-- Apply the identity rule when a known exposed card was hidden at the
checkpoint and the same card is now exposed on top again. A single-card
arrangement on top keeps its position while renewing the identity. -/
def restoreTopIdentity (owner old : Nat) (hidden : Bool) : EffI :=
  .look (fun g => if hidden && exposedTopId g owner == some old then 1 else 0) fun changed =>
    if changed = 1 then .arrange owner (fun _ o => o.p.id == old) true (fun _ _ => 0)
    else .prims 0 []

/-- An effect with distinct before, hidden, and restored states can use the
ordinary library arrangement path for the final identity change. -/
def withTopInterruption (owner : Nat) (interrupt restore : EffI) : EffI :=
  .look (fun g => ((exposedTopId g owner).map Nat.succ).getD 0) fun previous =>
    .seq interrupt (match previous with
      | 0 => restore
      | old + 1 => .look (fun g => if exposedTopId g owner != some old && !g.rvl.contains (old, none) then 1 else 0) fun hidden =>
        .seq restore (restoreTopIdentity owner old (hidden == 1)))

theorem withTopInterruption_restores (g : Game) (owner old : Nat) (interrupt restore : EffI)
    (initial : exposedTopId g owner = some old)
    (hidden : exposedTopId (interrupt.run g) owner ≠ some old)
    (noOtherReveal : (old, none) ∉ (interrupt.run g).rvl)
    (again : exposedTopId (restore.run (interrupt.run g)) owner = some old) :
    (withTopInterruption owner interrupt restore).run g =
      (EffI.arrange owner (fun _ o => o.p.id == old) true (fun _ _ => 0)).run
        (restore.run (interrupt.run g)) := by
  simp [withTopInterruption, restoreTopIdentity, EffI.run, initial, hidden, noOtherReveal, again]

theorem withTopInterruption_continuous (g : Game) (owner old : Nat) (interrupt restore : EffI)
    (initial : exposedTopId g owner = some old)
    (still : exposedTopId (interrupt.run g) owner = some old) :
    (withTopInterruption owner interrupt restore).run g = restore.run (interrupt.run g) := by
  simp [withTopInterruption, restoreTopIdentity, EffI.run, runPrims, initial, still]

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
  simp only [arrObjs, if_true, libraryPrefix, CR.Pile.putAt_top, List.filter_append, sel_lib, rest_lib]

/-- SCHEMA (arrangement on the bottom): the rest in its old order, then the chosen cards in the chosen order -/
theorem arrange_bottom (g : Game) (pl : Nat) (q : Game → GO → Bool) (key : Game → Nat → Nat) (hidden : NoPublicLibrary g) :
    lib ((EffI.arrange pl q false key).run g) pl = (lib g pl).filter (fun o => !q g o) ++ arrSel g pl (q g) (key g) := by
  rw [arrange_private g pl q false key hidden]
  show (arrObjs g pl (q g) false (key g)).filter (isZ .library pl) = _
  simp only [arrObjs, Bool.false_eq_true, if_false, List.filter_append, sel_lib, rest_lib]

private theorem library_putAt (pl : Nat) (rest chosen : List GO) (depth : Nat) :
    (CR.Pile.putAt rest (libraryPrefix pl rest depth) chosen).filter (isZ .library pl) =
      CR.Pile.putAt (rest.filter (isZ .library pl)) depth (chosen.filter (isZ .library pl)) := by
  induction rest generalizing depth with
  | nil => cases depth <;> simp [libraryPrefix, CR.Pile.putAt]
  | cons o rest ih =>
    cases depth with
    | zero => simp [libraryPrefix, CR.Pile.putAt]
    | succ depth =>
      cases own : isZ .library pl o
      · simpa [libraryPrefix, own, CR.Pile.putAt, List.filter_append] using ih (depth + 1)
      · simpa [libraryPrefix, own, CR.Pile.putAt, List.filter_append] using congrArg (o :: ·) (ih depth)

/-- 401.7: arranging at a specified depth counts only this player's
remaining library cards. If the position is out of range, the block
goes on the bottom of this library. -/
theorem arrange_depth (g : Game) (pl : Nat) (q : Game → GO → Bool)
    (key : Game → Nat → Nat) (depth : Nat) (hidden : NoPublicLibrary g) :
    lib ((EffI.arrange pl q true key depth).run g) pl =
      CR.Pile.putAt ((lib g pl).filter (fun o => !q g o)) depth (arrSel g pl (q g) (key g)) := by
  rw [arrange_private g pl q true key hidden depth]
  unfold lib arrObjs
  simp only [ite_true]
  rw [library_putAt, rest_lib, sel_lib]
  rfl

/-- 401.7: move the card first, then place the new library identity at the
requested position. A redirected or prevented move selects no library card. -/
def putLibraryNth (owner source position : Nat) : EffI :=
  .bind (.move source .library) fun newId =>
    .arrange owner (fun _ o => o.p.id == newId) true (fun _ _ => 0) (position - 1)

/-- The out-of-range position takes the same branch as an explicit
bottom placement, including when the remaining library is empty. -/
theorem putLibraryNth_short (owner source position : Nat) (g : Game)
    (hidden : NoPublicLibrary ((EffI.move source .library).run g))
    (short : let after := (EffI.move source .library).run g
      ((lib after owner).filter (fun o => !(o.p.id == g.fresh))).length < position) :
    let after := (EffI.move source .library).run g
    lib ((putLibraryNth owner source position).run g) owner =
      (lib after owner).filter (fun o => !(o.p.id == g.fresh)) ++
        arrSel after owner (fun o => o.p.id == g.fresh) (fun _ => 0) := by
  let after := (EffI.move source .library).run g
  change lib ((EffI.arrange owner (fun _ o => o.p.id == g.fresh) true (fun _ _ => 0)
    (position - 1)).run after) owner =
      (lib after owner).filter (fun o => !(o.p.id == g.fresh)) ++
        arrSel after owner (fun o => o.p.id == g.fresh) (fun _ => 0)
  rw [arrange_depth _ _ _ _ _ hidden]
  dsimp only at short
  have depth : ((lib ((EffI.move source .library).run g) owner).filter
      (fun o => !(o.p.id == g.fresh))).length ≤ position - 1 := by omega
  simp only [CR.Pile.putAt, List.take_of_length_le depth, List.drop_of_length_le depth, List.append_nil]
  rfl

/-- an arrangement moves nothing between zones: same objects (a permutation), no new ids, no events -/
theorem arrange_same_objects (g : Game) (pl : Nat) (q : Game → GO → Bool) (tp : Bool) (key : Game → Nat → Nat) (hidden : NoPublicLibrary g) :
    ((EffI.arrange pl q tp key).run g).objs.Perm g.objs ∧ ((EffI.arrange pl q tp key).run g).fresh = g.fresh ∧
      ((EffI.arrange pl q tp key).run g).evs = g.evs := by
  rw [arrange_private g pl q tp key hidden]
  exact ⟨arrObjs_perm g pl (q g) tp (key g), rfl, rfl⟩

private theorem renewal_keeps_graveyard (g : Game) (q : GO → Bool) (owner : Nat)
    (ordered : List GO) (next : Nat) :
    (renewLibraryIds g q next ordered).1.filter (isZ .graveyard owner) =
      ordered.filter (isZ .graveyard owner) := by
  induction ordered generalizing next with
  | nil => rfl
  | cons o rest ih =>
    simp only [renewLibraryIds]
    split
    · rename_i revealed
      have zone : o.zone = .library := by
        simp only [reorderRevealed, Bool.and_eq_true, beq_iff_eq] at revealed
        exact revealed.1.1
      simp [isZ, zone, ih]
    · simp only [ih, List.filter_cons]

private theorem arrange_ordered_keeps_graveyard (g : Game) (pl owner : Nat) (q : GO → Bool)
    (top : Bool) (key : Nat → Nat) (depth : Nat) :
    (arrObjs g pl q top key depth).filter (isZ .graveyard owner) =
      g.objs.filter (isZ .graveyard owner) := by
  let grave := isZ .graveyard owner
  let rest := g.objs.filter (fun o => !(isZ .library pl o && q o))
  have noChosen : (arrSel g pl q key).filter grave = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro o present
    have library := (List.mem_filter.mp (List.mem_mergeSort.mp present)).2
    have zone : o.zone = .library := by simp [isZ] at library; exact library.1.1
    simp [grave, isZ, zone]
  have same : rest.filter grave = g.objs.filter grave := by
    simp only [rest, List.filter_filter]
    congr 1
    funext o
    cases old : grave o
    · simp [old]
    · have zone : o.zone = .graveyard := by
        simp only [grave, isZ, Bool.and_eq_true, beq_iff_eq] at old
        exact old.1
      simp [isZ, zone]
  change (if top then CR.Pile.putAt rest (libraryPrefix pl rest depth) (arrSel g pl q key)
    else rest ++ arrSel g pl q key).filter grave = g.objs.filter grave
  cases top
  · simp [noChosen, same]
  · simp only [ite_true, CR.Pile.putAt, List.filter_append, noChosen, List.append_nil]
    rw [← List.filter_append, List.take_append_drop, same]

/-- 404.2: a library arrangement cannot change the order or identities
of graveyard cards, including when it renews revealed library cards. -/
theorem arrange_keeps_graveyard (g : Game) (pl owner : Nat) (q : Game → GO → Bool)
    (top : Bool) (key : Game → Nat → Nat) (depth : Nat) :
    Visibility.graveyardCards ((EffI.arrange pl q top key depth).run g) owner =
      Visibility.graveyardCards g owner := by
  simp only [Visibility.graveyardCards, EffI.run, commitReorder, renewal_keeps_graveyard,
    arrange_ordered_keeps_graveyard, Visibility.graveyardBefore, Visibility.graveyardPlacement]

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

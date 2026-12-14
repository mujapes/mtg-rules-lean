import CR.CovW1c_K25
/-!
# W1c K10: shuffles that happen whatever was moved, and an object at a fixed position (on the machine)

Quantified over every game, player, random order (Game.rnd) and choice.
-/
namespace CR.CovW1c_K10
open CR CR.Gm CR.GameValid CR.CovW1_K25 CR.CovW1c_K25

/-- SCHEMA (701.24c): "shuffle these objects into the library" = move them (any number of EffI steps,
which may move nothing) then shuffle: the library is shuffled even if none of the objects was where it
was expected: afterwards pl's library is exactly its cards in the random order -/
theorem shuffle_anyway (pl : Nat) (mv : EffI) (g : Game) (hidden : NoPublicLibrary (mv.run g)) :
    let g1 := mv.run g
    lib ((EffI.seq mv (.bottom pl (fun _ => true))).run g) pl =
      (g1.objs.filter (fun o => isZ .library pl o && true)).mergeSort (fun a b => decide (g1.rnd a.p.id ≤ g1.rnd b.p.id)) := by
  intro g1
  show lib ((EffI.bottom pl (fun _ => true)).run g1) pl = _
  rw [bot_lib g1 pl _ hidden]
  have : (lib g1 pl).filter (fun _ => !true) = [] := by simp
  rw [this, List.nil_append]

/-- SCHEMA (701.24g): shuffling while one object c is put at the top: the library is the object c (every
card with that id) on top, then the other cards in the random order -/
theorem shuffle_one_top (pl c : Nat) (key : Game → Nat → Nat) (g : Game) (hidden : NoPublicLibrary g) :
    let g1 := (EffI.bottom pl (fun o => !(o.p.id == c))).run g
    let res := (EffI.seq (.bottom pl (fun o => !(o.p.id == c))) (.arrange pl (fun _ o => o.p.id == c) true key)).run g
    lib res pl = arrSel g1 pl (fun o => o.p.id == c) (key g1) ++
        (g.objs.filter (fun o => isZ .library pl o && !(o.p.id == c))).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id)) ∧
      ∀ x ∈ arrSel g1 pl (fun o => o.p.id == c) (key g1), x.p.id = c := by
  intro g1 res
  refine ⟨shuffle_keep_top pl (fun o => o.p.id == c) key g hidden, ?_⟩
  intro x hx
  unfold arrSel at hx
  have := (List.mem_filter.mp (List.mem_mergeSort.mp hx)).2
  simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2


theorem freeze_add (pl : Nat) (k : List Nat → EffI) :
    ∀ (n m : Nat) (acc : List Nat), freeze pl (n + m) acc k = freeze pl n acc (fun ids => freeze pl m ids k)
  | 0, m, acc => by rw [Nat.zero_add]; rfl
  | n + 1, m, acc => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [freeze]
    congr 1; funext i; exact freeze_add pl k n m _

/-- SCHEMA (701.25b): surveilling n while looking at m additional cards: the m cards are looked at after
the first n and are included among the cards the player puts into the graveyard or back on top (one
choice over all n + m looked-at cards) -/
theorem surveil_extra (pl n m : Nat) (gy : Nat → Bool) (key : Game → Nat → Nat) (g : Game) :
    (surveilCore pl (n + m) gy key).run g =
      (freeze pl n [] fun ids0 => freeze pl m ids0 fun ids =>
        .seq (toGy (ids.filter gy)) (.arrange pl (fun _ o => ids.contains o.p.id && !gy o.p.id) true key)).run g := by
  unfold surveilCore; rw [freeze_add]

end CR.CovW1c_K10

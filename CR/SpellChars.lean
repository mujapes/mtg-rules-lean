import CR.LayerType
import CR.GameValidStackP3
/-!
# 112.3 / 112.4: a spell's characteristics, and effects on a permanent spell follow it (R18)

112.3: a noncopy spell's characteristics are those printed on its card as modified by continuous
effects (613). On the loop's layer 4 (LayerType.tyG): the printed types (`start`: Perm.tyP, else the
card's name) with the game's type-changing effects for its id applied in timestamp order.

112.4: if a resolving spell or ability changed the characteristics of a permanent spell, that effect
continues to apply to the permanent. R18 ENGINE FIX: the loop's resolution (GameValidStackP3.moveStackObj,
used by leaveStack / effF) gave the permanent a new id (400.7) and left the Game.teffs / Game.pteffs
entries on the old spell id, so they silently stopped applying. moveStackObj now rekeys them to the new
id when the destination is the battlefield (`rekey`); any other destination (graveyard after
resolving or being countered) keeps 400.7: the entries stay on the old id, which no object has.
-/
namespace CR.SpellChars
open CR CR.Gm CR.GameValid CR.GameValidStack

/-! ## 112.3 -/

/-- 112.3: with no effect on it, a spell's types are the printed ones -/
theorem spell_printed (base) (g : Game) (o : GO) (h : ∀ e ∈ g.teffs, e.1 ≠ o.p.id) (hA : apTE g = []) (hX : impE base g o = []) (hR : rowsT g = []) :
    tyG base g o = start base (keyT g o) := by
  rw [tyG_old base g o hR]; unfold tyOld; rw [impE_keyT_nil base g o hX, hA, List.nil_append, List.nil_append]; unfold tyD
  suffices ∀ (l : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool))) cur, (∀ e ∈ l, e.1 ≠ o.p.id) →
      (l.map teOf).foldl (fun cur e => if e.id = o.p.id then applyT e cur else cur) cur = cur from this _ _ h
  intro l; induction l with
  | nil => intro cur _; rfl
  | cons e l ih =>
    intro cur hl
    simp only [List.map_cons, List.foldl_cons]
    have : (teOf e).id ≠ o.p.id := hl e (by simp)
    rw [if_neg this]; exact ih cur (fun x hx => hl x (by simp [hx]))

/-- 112.3 + 613.7: the effects on the spell apply in timestamp order, a later one after an earlier one -/
theorem spell_effects_order (base) (g : Game) (o : GO) (e) (he : e.1 = o.p.id) (hA : apTE g = []) (hX : impE base g o = []) (hR : rowsT g = []) :
    tyG base { g with teffs := g.teffs ++ [e] } o = applyT (teOf e) (tyG base g o) := by
  have hA' : apTE { g with teffs := g.teffs ++ [e] } = [] := hA
  have hX' : impE base { g with teffs := g.teffs ++ [e] } o = [] := hX
  rw [tyG_old base { g with teffs := g.teffs ++ [e] } o hR, tyG_old base g o hR, keyT_teffs]
  have hX2 : impE base { g with teffs := g.teffs ++ [e] } (keyT g o) = [] := impE_keyT_nil base g o hX
  simp [tyOld, impE_keyT_nil base g o hX, hX2, hA, hA', tyD, List.foldl_append, teOf, he, keyT_id]

/-! ## 112.4 -/

theorem fold_rekey (t n : Nat) (o o' : GO) (ho : o.p.id = t) (ho' : o'.p.id = n) :
    ∀ (l : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool))) cur, (∀ e ∈ l, e.1 ≠ n) →
      ((rekey t n l).map teOf).foldl (fun cur e => if e.id = o'.p.id then applyT e cur else cur) cur =
      (l.map teOf).foldl (fun cur e => if e.id = o.p.id then applyT e cur else cur) cur
  | [], cur, _ => rfl
  | e :: l, cur, hl => by
    simp only [rekey, List.map_cons, List.foldl_cons] at *
    have hn : e.1 ≠ n := hl e (by simp)
    have ih := fold_rekey t n o o' ho ho' l
    by_cases he : e.1 = t
    · rw [if_pos he]
      have h1 : (teOf (n, e.2)).id = o'.p.id := by simp [teOf, ho']
      have h2 : (teOf e).id = o.p.id := by simp [teOf, he, ho]
      rw [if_pos h1, if_pos h2]
      have : applyT (teOf (n, e.2)) cur = applyT (teOf e) cur := rfl
      rw [this]; exact ih _ (fun x hx => hl x (by simp [hx]))
    · rw [if_neg he]
      have h1 : (teOf e).id ≠ o'.p.id := by simp [teOf, ho']; exact hn
      have h2 : (teOf e).id ≠ o.p.id := by simp [teOf, ho]; exact he
      rw [if_neg h1, if_neg h2]; exact ih _ (fun x hx => hl x (by simp [hx]))

/-- the permanent a resolving permanent spell becomes -/
def entered (g : Game) (o : GO) : GO :=
  { o with zone := .battlefield, token := o.token || o.copy, p := entCopyZ g o .battlefield (entS g o .battlefield (entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn)) }   -- 614.12 (R27), R54 hook; W1c: entry controller (616.1b)

/-- the moved spell: the new object is in the game and the type-changing effects now name it -/
theorem move_bf (g : Game) (t : Nat) (o : GO) (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    entered g o ∈ (moveStackObj g t .battlefield).objs ∧
    (moveStackObj g t .battlefield).teffs = rekey t g.fresh g.teffs ∧
    (moveStackObj g t .battlefield).pteffs = rekey t g.fresh g.pteffs := by
  unfold moveStackObj; rw [hf]; simp [entered, StickerClock.renewSelected]

/-- 112.4 THEOREM: the permanent's layer-4 types after resolving are the spell's types just before,
with every type-changing effect that applied to the spell still applied (the fresh id names no entry,
which Valid-style freshness gives; the spell was not a crewed or attached object) -/
theorem effects_follow (base) (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hfr : ∀ e ∈ g.teffs, e.1 ≠ g.fresh) (hs : start base (entered g o) = start base o) (hA : apTE g = []) (hA' : apTE (moveStackObj g t .battlefield) = []) (hX : impE base g o = []) (hX' : impE base (moveStackObj g t .battlefield) (entered g o) = []) (hl : l1Hit g o.p.id = false) (hl' : l1Hit (moveStackObj g t .battlefield) (entered g o).p.id = false) (hR : rowsT g = []) (hR' : rowsT (moveStackObj g t .battlefield) = []) :
    tyG base (moveStackObj g t .battlefield) (entered g o) = tyG base g o := by
  have ho : o.p.id = t := by
    have := List.find?_some hf; simp at this; exact this.1
  rw [tyG_old_plain base _ _ hR' hl', tyG_old_plain base g o hR hl]; unfold tyOld; rw [hX, hX', hA, hA', List.nil_append, List.nil_append, (move_bf g t o hf).2.1]
  unfold tyD; rw [hs]
  exact fold_rekey t g.fresh o (entered g o) ho (by simp [entered, entS_id, entO_id]) g.teffs _ hfr

/-- A spell with a single printed type line keeps it as it enters without
a copy replacement. Spell-only crew and attachment conditions are excluded. -/
theorem start_entered (base) (g : Game) (o : GO) (hc : o.p.kw.testBit SB.Flag.eotCre = false)
    (ha : o.p.attached = none) (hcp : g.entCp o = 0) (printed : combinedSplitTypes base o = none) :
    start base (entered g o) = start base o := by
  have entry : combinedSplitTypes base (entered g o) = none := by
    simp [combinedSplitTypes, show (entered g o).zone = Zone.battlefield from rfl]
  simp only [start, entry, printed, Option.getD_none]
  simp [entCopyZ_none _ _ _ _ hcp, GO.prototypeBase, printedTypes, entered, entS, entO,
    SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF, ha, hc, Nat.testBit_or]
  intro h
  simp [SB.Flag.sick, SB.Flag.eotCre] at h
  exact absurd h (by decide)

/-- 400.7 kept: to any other zone (countered, or an instant/sorcery resolving) the effects stay on the
old id: nothing follows -/
theorem move_other (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .battlefield) :
    (moveStackObj g t z).teffs = g.teffs ∧ (moveStackObj g t z).pteffs = g.pteffs := by
  unfold moveStackObj; split <;> simp [hz, StickerClock.renewSelected]

end CR.SpellChars

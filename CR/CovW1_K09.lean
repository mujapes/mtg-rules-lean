import CR.DmgLoop
import CR.GameValidP3
/-!
# W1 K09: regeneration (701.19, 614.8) and depleting prevention shields (615.7) on the machine

Regeneration: a resolving effect creates a shield on the permanent (`regenE`, an `EffI.gen`: GO.rgn
gets the current turn tag Game.cleanups); the loop's destroy (`EffI.destroy`, destroyZ) consults it:
"the next time it would be destroyed this turn, instead remove all damage marked on it and tap it".

Prevention "the next N damage that would be dealt to t" (615.7): a record [t, N, k] in the extension
store (tag 40); the damage path's replacement step (`primRD`, combat damage, RCtx.reps) offers the
prevention effect `shRep`, and the W1 write-back hook (Game.repW, here `shW`) lowers N by what it
prevented. Quantified over every game, source, target and amount.
-/
namespace CR.CovW1_K09
open CR CR.Gm CR.GameValid

/-! ## regeneration -/

def regenH (t : Nat) (g : Game) (o : GO) : GO :=
  if o.p.id == t && onBf o then { o with rgn := g.cleanups :: o.rgn } else o

theorem regenH_kept (t : Nat) (g : Game) : Kept (regenH t g) := fun o => by
  unfold regenH; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem id_book : BookOnly (fun g => g) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 701.19a: "regenerate t" as the effect of a resolving spell or ability: a regeneration shield -/
def regenE (t : Nat) : EffI := .gen (regenH t) (fun g => g) (regenH_kept t) id_book

/-- 701.19c: creating the shield is not regenerating: the permanent's record (damage, tapped, every
characteristic) is untouched; only the shield exists afterwards -/
theorem regenE_record (t : Nat) (g : Game) :
    ((regenE t).run g).objs.map (·.p) = g.objs.map (·.p) := by
  show (g.objs.map (regenH t g)).map (·.p) = g.objs.map (·.p)
  simp only [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp, regenH]; split <;> rfl

def cantRegenerate (target : Nat) (eot : Bool := true) : EffI :=
  .book (fun g =>
    let ending : Int := if eot then (g.cleanups : Int) else -1
    { g with ext := fun tag =>
        if tag == noRegenerationTag then g.ext tag ++ [[(target : Int), ending]]
        else g.ext tag }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem cantRegenerate_blocks_shield (target : Nat) (eot : Bool) (g : Game) (o : GO)
    (id : o.p.id = target) :
    regenerationShieldApplies ((cantRegenerate target eot).run g) o = false := by
  cases eot <;> simp [cantRegenerate, EffI.run, regenerationShieldApplies, regenerationForbidden, lsLive, id, List.any_append]

/-- SCHEMA (701.19a, 614.8, 701.8c): destruction of a permanent (not indestructible) that has a
regeneration shield made this turn is replaced: it stays on the battlefield as the same object, one
shield is used, all damage and the deathtouch mark are removed and it becomes tapped -/
theorem regen_replaces (g : Game) (t : Nat) (rz : Zone → Zone) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = false) (hr : regAlive g.cleanups o = true) (allowed : regenerationForbidden g o.p.id = false) :
    (EffI.destroy t rz).run g = onObj g t (dRep g.cleanups) ∧
      (dRep g.cleanups o).zone = .battlefield ∧ (dRep g.cleanups o).p.id = o.p.id ∧
      (dRep g.cleanups o).p.damage = 0 ∧ (dRep g.cleanups o).p.tapped = true ∧ (dRep g.cleanups o).p.dt = false ∧
      (dRep g.cleanups o).rgn = o.rgn.erase g.cleanups := by
  have hz : o.zone = .battlefield := by
    have := List.find?_some hf; simp [onBf] at this; exact this.2
  refine ⟨?_, by simp [dRep, hz], rfl, by simp [dRep, hr], by simp [dRep, hr], by simp [dRep, hr], by simp [dRep, hr]⟩
  simp only [EffI.run, destroyZ, hf, hi, hr, regenerationShieldApplies, allowed, Bool.not_false,
    Bool.and_true, Bool.false_eq_true, ite_false, Bool.true_or, ite_true]
  rw [repOff_eq]
  have objects : (onObj g t (destructionReplacement g)).objs =
      (onObj g t (dRep g.cleanups)).objs := by
    simp only [onObj]
    apply List.map_congr_left
    intro x _
    split
    · rename_i selected
      have found := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq, onBf] at selected found
      have actual : x.p.id = o.p.id := selected.1.trans found.1.symm
      simp [destructionReplacement, actual, allowed]
    · rfl
  exact congrArg (fun (objects : List GO) => { g with objs := objects }) objects

/-- 701.19a "this turn": a shield made on an earlier turn (another cleanup tag) does not replace the
destruction; with no shield counter either, the permanent is destroyed (moved, 701.8a) -/
theorem regen_expired (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = false) (hr : regAlive g.cleanups o = false)
    (hs : o.p.ctrs.contains SB.CK.shield = false) :
    (EffI.destroy t).run g = StickerClock.renewMoved g (moveBf g t (finZ o)) := by
  simp only [EffI.run, destroyZ, hf, hi, regenerationShieldApplies, hr, Bool.false_and, hs, Bool.false_eq_true, ite_false, Bool.false_or]
  rw [if_neg (by simp [finAfter, (finZ_ne o).1, (finZ_ne o).2])]
  simp [finAfter]

/-- 701.19a end to end: regenerate t, then destroy t in the same turn: t is still on the battlefield -/
theorem regen_then_destroy (g : Game) (t : Nat) (o : GO) (hf : findBf ((regenE t).run g) t = some o)
    (hi : o.p.has SB.Flag.indestr = false) (hr : regAlive ((regenE t).run g).cleanups o = true)
    (allowed : regenerationForbidden ((regenE t).run g) o.p.id = false) :
    (EffI.destroy t).run ((regenE t).run g) = onObj ((regenE t).run g) t (dRep g.cleanups) :=
  (regen_replaces ((regenE t).run g) t id o hf hi hr allowed).1

/-! ## depleting prevention shields (615.7) -/

def shTag : Nat := 40

/-- the prevention effect of record [t, N, k]: damage to t is reduced by N (all of it if N ≥ amount) -/
def shRep (t : Nat) (a : Nat) (k : Nat) : Rep Prim where
  tag := k
  tier := 0
  applies := fun e => match e with | .dmg t' n => t' == t && 0 < n && 0 < a | _ => false
  rewrite := fun e => match e with
    | .dmg t' n => if n ≤ a then none else some (.dmg t' (n - a))
    | e => some e

/-- 615.7 write-back: the shield k loses what it prevented (amount before minus amount after) -/
def used (k : Nat) (tr : List (Nat × Nat × Nat)) : Nat := ((tr.filter (·.1 == k)).map (fun x => x.2.1 - x.2.2)).sum

def shW (tr : List (Nat × Nat × Nat)) (x : Nat → List (List Int)) : Nat → List (List Int) :=
  fun s => if s = shTag then (x shTag).map (fun r => match r with
      | [t, a, k] => [t, max 0 (a - (used k.toNat tr : Int)), k]
      | r => r) else x s

theorem getD_single {α : Type} (r : α) (i : Nat) : [r].getD i r = r := by
  cases i <;> simp

/-- SCHEMA 615.7 (all of it): damage n ≤ N to t meets the shield: no damage is dealt (no event, no
results), and the shield records that it prevented n -/
theorem shield_absorbs (sp : SB.Perm) (pick) (src : Nat) (g : Game) (t n a k : Nat) (hn : 0 < n) (hna : n ≤ a) :
    primRD sp pick [shRep t a k] src g (.dmg t n) = wbG [(k, n, 0)] g := by
  have ha : 0 < a := Nat.lt_of_lt_of_le hn hna
  have hnz : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hc : cands [shRep t a k] (.dmg t n) = [shRep t a k] := by
    simp [cands, shRep, hn, ha]
  have hrep : (replace pick [shRep t a k] (.dmg t n)).1 = none := by
    simp only [replace, List.length_singleton, replaceF, hc, getD_single]
    simp [shRep, hna]
  have htr : replTrace pick [shRep t a k] (.dmg t n) = [(k, n, 0)] := by
    simp only [replTrace, List.length_singleton, replTraceF, hc, getD_single]
    simp [shRep, hna, Prim.amt]
  simp only [primRD, nullP, hrep, htr]
  simp [hnz, wbG]

/-- SCHEMA 615.7 (part of it): damage n > N to t: the shield prevents N, n - N is dealt with all its
results (primD: 120.3 results, lifelink, deathtouch, ...), and the shield records that it prevented N -/
theorem shield_reduces (sp : SB.Perm) (pick) (src : Nat) (g : Game) (t n a k : Nat) (ha : 0 < a) (hna : a < n) :
    primRD sp pick [shRep t a k] src g (.dmg t n) =
      primD sp src (wbG [(k, n, n - a)] g) (.dmg t (n - a)) := by
  have hn : 0 < n := Nat.lt_trans ha hna
  have hnz : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hle : ¬ n ≤ a := Nat.not_le.mpr hna
  have hc : cands [shRep t a k] (.dmg t n) = [shRep t a k] := by
    simp [cands, shRep, hn, ha]
  have hrep : (replace pick [shRep t a k] (.dmg t n)).1 = some (.dmg t (n - a)) := by
    simp only [replace, List.length_singleton, replaceF, hc, getD_single]
    simp [shRep, hle]
  have htr : replTrace pick [shRep t a k] (.dmg t n) = [(k, n, n - a)] := by
    simp only [replTrace, List.length_singleton, replTraceF, hc, getD_single]
    simp [shRep, hle, Prim.amt]
  simp only [primRD, nullP, hrep, htr]
  simp [hnz, wbG]

/-- 615.7 write-back with the shield card data (Game.repW = shW): after the event, the record [t, N, k]
holds N minus what was prevented (here the whole amount N - n, or 0) -/
theorem shW_row (tr : List (Nat × Nat × Nat)) (x : Nat → List (List Int)) (t a k : Int)
    (h : x shTag = [[t, a, k]]) :
    shW tr x shTag = [[t, max 0 (a - (used k.toNat tr : Int)), k]] := by
  simp [shW, h]

theorem used_one (k n m : Nat) : used k [(k, n, m)] = n - m := by simp [used]


end CR.CovW1_K09

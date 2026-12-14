import CR.CovW3_K26
import CR.CovW1c_K25
/-!
# W3 K26: rad counters (729.1, 729.1a, 122.1i): the game-inherent trigger on the machine

Rad counters are player counters (Game.pctr player radK). The inherent triggered ability (no source,
controlled by that player) is a row of the game-inherent table (Game.gT, W3 hub; the view carries
pctr since W3b): at the beginning of a player's precombat main phase (step code 3), if they have one
or more rad counters; checked again as it resolves (603.4). Its effect mills that many cards one at a
time; for each nonland card milled the player loses 1 life ("from radiation", 729.1a) and a rad counter.
-/
namespace CR.CovW3_K26b
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW1_K25 CR.CovW1c_K25

def radK : Nat := 3

def radT : GV → Event → List (Nat × Nat) := fun v e => match e with
  | .begin 3 ap => if 0 < v.pctr ap radK then [(ap, ap)] else []
  | _ => []

/-- remove one rad counter from pl -/
def radDec (pl : Nat) : EffI :=
  .book (fun g => { g with pctr := fun q k => if q = pl ∧ k = radK then g.pctr q k - 1 else g.pctr q k }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- mill one card (the top card of pl's library, if any); a nonland one costs 1 life and a rad counter -/
def radStep (pl : Nat) : EffI :=
  .look (fun g => if (lib g pl).isEmpty then 0 else nthId g pl 0 + 1) fun c =>
  if c = 0 then .prims 0 [] else
  .look (fun g => if topLand g (c - 1) then 1 else 0) fun l =>
  .seq (.move (c - 1) .graveyard) (if l = 1 then .prims 0 [] else .seq (.prims 0 [.life pl (-1)]) (radDec pl))

def radMill (pl : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | n + 1 => .seq (radStep pl) (radMill pl n)

/-- the effect for the key (subject = the player): if they still have rad counters, mill that many -/
def radE (k : Nat × Nat) : EffI :=
  ifE (fun g => decide (0 < g.pctr (ktX k) radK)) (.look (fun g => g.pctr (ktX k) radK) (radMill (ktX k)))

/-- THEOREM (729.1, 122.1i): the rad ability triggers exactly at the beginning of a player's precombat
main phase when that player has one or more rad counters, controlled by that player (no source) -/
theorem rad_iff (v : GV) (e : Event) (cx : Nat × Nat) :
    cx ∈ radT v e ↔ ∃ ap, e = .begin 3 ap ∧ 0 < v.pctr ap radK ∧ cx = (ap, ap) := by
  unfold radT; split
  · rename_i ap; constructor
    · intro h; split at h
      · rename_i hc; simp at h; exact ⟨ap, rfl, hc, h⟩
      · cases h
    · rintro ⟨a, ha, hh, rfl⟩; simp at ha; subst ha; simp [hh]
  · constructor
    · intro h; cases h
    · rintro ⟨a, rfl, _⟩; rename_i hh; exact absurd rfl (hh a)

theorem rad_fires (g : Game) (j : Nat) (ht : g.gT[j]? = some radT) (ap : Nat) (hr : 0 < g.pctr ap radK) :
    (⟨ap, (ap, gtKey j ap ap)⟩ : Waiting (Nat × Nat)) ∈ gtFires g (.begin 3 ap) :=
  (gt_fires_iff g _ _).mpr ⟨j, radT, ht, (ap, ap), (rad_iff _ _ _).mpr ⟨ap, rfl, hr, rfl⟩, rfl⟩

/-- THEOREM (729.1, 603.4): with no rad counter left when it resolves, the ability does nothing;
otherwise it mills as many cards as the player has rad counters then -/
theorem rad_eff (k : Nat × Nat) (g : Game) :
    (radE k).run g = if 0 < g.pctr (ktX k) radK then (radMill (ktX k) (g.pctr (ktX k) radK)).run g else g := by
  rw [radE, ifE_run]; by_cases h : 0 < g.pctr (ktX k) radK <;> simp [h, EffI.run]

/-- THEOREM (729.1, 729.1a): one card milled: from an empty library nothing happens; a land goes to the
graveyard and that's all; a nonland card goes to the graveyard and then the player loses 1 life
(life lost from radiation) and one rad counter -/
theorem radStep_eff (pl : Nat) (g : Game) (hne : lib g pl ≠ []) (hnl : topLand g (nthId g pl 0) = false) :
    (radStep pl).run g = (radDec pl).run (runPrims 0 ((EffI.move (nthId g pl 0) .graveyard).run g) [.life pl (-1)]) := by
  simp [radStep, EffI.run, hne, hnl]

theorem radStep_empty (pl : Nat) (g : Game) (he : lib g pl = []) : (radStep pl).run g = g := by
  simp [radStep, EffI.run, he, runPrims]

theorem radDec_pctr (pl : Nat) (g : Game) : ((radDec pl).run g).pctr pl radK = g.pctr pl radK - 1 := by
  simp [radDec, EffI.run]

end CR.CovW3_K26b

import CR.GameAbil
import CR.GameValidP3
/-!
# 113.10, 113.10b: an effect that removes an ability removes all instances of it (R36, loop layer 6)

* 113.10 "Effects can add or remove abilities of objects. ... An effect that removes an ability will state
  that the object 'loses' that ability."
* 113.10b "Effects that remove an ability remove all instances of it."
On the loop keyword abilities are layer-6 characteristics read NOW (Gm.kw6: flag bits; Gm.kwP6: the
parameterised instances, e.g. ward costs, protection qualities), each the result of the layer-6 effects of
the game in timestamp order (613.7, Layers.chars). `loseKwE o ts k d` is the effect-language instruction
"o loses keyword k" (bookkeeping: a Game.kweffs entry). When it is the latest layer-6 effect on o, o has
neither the flag nor any instance of k, whatever earlier effects or printed text gave.
-/
namespace CR.LoseAbility
open CR CR.Gm CR.GameValid

/-- clear flag bit k -/
def clr (k x : Nat) : Nat := if x.testBit k then x ^^^ 2 ^ k else x

theorem clr_bit (k x : Nat) : (clr k x).testBit k = false := by
  unfold clr; split
  · rename_i h; simp [Nat.testBit_xor, h, Nat.testBit_two_pow_self]
  · rename_i h; simpa using h

/-- the layer-6 effect "loses keyword k" (flag and every parameterised instance) -/
def loseKE (o ts k : Nat) (d : DDur) (tag : Nat) : KE :=
  ⟨o, ⟨.ability, ts, 0, 0, clr k⟩, d, tag, fun l => l.filter (·.1 != k)⟩

/-- 113.10: "o loses keyword k" as an instruction of the effect language (bookkeeping only) -/
def loseKwE (o ts k : Nat) (d : DDur) : EffI :=
  .book (fun g => { g with kweffs := g.kweffs ++ [loseKE o ts k d g.cleanups] }) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem loseKwE_adds (o ts k : Nat) (d : DDur) (g : Game) :
    loseKE o ts k d g.cleanups ∈ ((loseKwE o ts k d).run g).kweffs := by
  simp [loseKwE, EffI.run]

/-- THEOREM (113.10/113.10b, flag): the latest layer-6 effect on o being a loss of k, o does not have k now -/
theorem loses_flag (g : Game) (o : GO) (ts k : Nat) (d : DDur) (tag : Nat)
    (hL : (loseKE o.p.id ts k d tag).e ∈ desEff o ++ kwEffsOf g o) (hs : lsAll g 6 .ability = [])
    (hlast : ∀ e ∈ desEff o ++ kwEffsOf g o, e ≠ (loseKE o.p.id ts k d tag).e →
      CR.before (loseKE o.p.id ts k d tag).e e = false) :
    (kw6 g o).testBit k = false := by
  rw [kw6_old g o hs]; exact last_prop _ _ _ (fun x => x.testBit k = false) hL (fun x => clr_bit k x) hlast

/-- THEOREM (113.10b, all instances): the latest parameterised layer-6 effect on o being a loss of k, no
instance of k is left (every ward cost, every protection quality, ...) -/
theorem loses_all_instances (g : Game) (o : GO) (ts k : Nat) (d : DDur) (tag : Nat)
    (hL : (loseKE o.p.id ts k d tag).pEff ∈ kwPEffsOf g o)
    (hlast : ∀ e ∈ kwPEffsOf g o, e ≠ (loseKE o.p.id ts k d tag).pEff →
      CR.before (loseKE o.p.id ts k d tag).pEff e = false)
    (hP : lsAllP g = []) (hX : (g.ext lsTag).filterMap (UNow.uX g) = []) (hT : g.txt.filter (·.1 == o.p.id) = []) : ∀ x ∈ kwP6 g o, x.1 ≠ k := by
  rw [kwP6_eq _ _ hP hX hT]
  have := last_prop (kwpBase g o) (kwPEffsOf g o) _ (fun l : List (Nat × Nat) => ∀ x ∈ l, x.1 ≠ k) hL
    (fun l x hx => by
      simp only [KE.pEff, loseKE, List.mem_filter, bne_iff_ne, ne_eq] at hx
      exact hx.2) hlast
  exact this

end CR.LoseAbility

import CR.UNowTie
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

/-- 113.11: prevent the chosen object from having this keyword
through the given duration, independently of the grant's timestamp. -/
def cantHaveKeyword (object flag : Nat) (untilCleanup : Bool) : EffI :=
  .book (fun g =>
    let expires : Int := if untilCleanup then Int.ofNat g.cleanups else -1
    { g with ext := fun key =>
      if key = keywordBanTag then g.ext key ++ [[Int.ofNat object, Int.ofNat flag, expires]]
      else g.ext key })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem cantHaveKeyword_record (object flag : Nat) (untilCleanup : Bool) (g : Game) :
    ((cantHaveKeyword object flag untilCleanup).run g).ext keywordBanTag =
      g.ext keywordBanTag ++ [[Int.ofNat object, Int.ofNat flag,
        if untilCleanup then Int.ofNat g.cleanups else -1]] := by
  simp [cantHaveKeyword, EffI.run]

/-- 113.11: once the effect applies, neither a keyword bit nor a
parameterized instance is visible to the loop's keyword readers. -/
theorem cantHaveKeyword_absent (o : GO) (flag : Nat) (untilCleanup : Bool) (g : Game) :
    let after := (cantHaveKeyword o.p.id flag untilCleanup).run g
    (kw6 after o).testBit flag = false ∧ ∀ param, (flag, param) ∉ kwP6 after o := by
  dsimp only
  have banned : (keywordBanMask ((cantHaveKeyword o.p.id flag untilCleanup).run g) o.p.id).testBit flag = true := by
    unfold keywordBanMask
    rw [cantHaveKeyword_record]
    cases untilCleanup <;> simp [List.foldl_append, lsLive,
      cantHaveKeyword, EffI.run, Nat.testBit_or, Nat.testBit_two_pow_self]
  exact ⟨kw6_banned _ _ _ banned, fun param => kwP6_banned _ _ _ param banned⟩

/-- 113.10: "o loses keyword k" as an instruction of the effect language (bookkeeping only) -/
def loseKwE (o ts k : Nat) (d : DDur) : EffI :=
  .book (fun g => { g with kweffs := g.kweffs ++ [loseKE o ts k d g.cleanups] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem loseKwE_adds (o ts k : Nat) (d : DDur) (g : Game) :
    loseKE o ts k d g.cleanups ∈ ((loseKwE o ts k d).run g).kweffs := by
  simp [loseKwE, EffI.run]

/-- THEOREM (113.10/113.10b, flag): the latest layer-6 effect on o being a loss of k, o does not have k now -/
theorem loses_flag (g : Game) (o : GO) (ts k : Nat) (d : DDur) (tag : Nat)
    (hL : (loseKE o.p.id ts k d tag).e ∈ desEff o ++ kwEffsOf g o) (hs : lsAll g 6 .ability = [])
    (hlast : ∀ e ∈ desEff o ++ kwEffsOf g o, e ≠ (loseKE o.p.id ts k d tag).e →
      CR.before (loseKE o.p.id ts k d tag).e e = false) :
    (kw6 g o).testBit k = false := by
  have lost := last_prop (l1 g o.p).kw _ _ (fun x => x.testBit k = false) hL (fun x => clr_bit k x) hlast
  simp [kw6_old g o hs, lsBits, Nat.testBit_xor, Nat.testBit_and, lost]

/-- THEOREM (113.10b, all instances): the latest parameterised layer-6 effect on o being a loss of k, no
instance of k is left (every ward cost, every protection quality, ...) -/
theorem loses_all_instances (g : Game) (o : GO) (ts k : Nat) (d : DDur) (tag : Nat)
    (hL : (loseKE o.p.id ts k d tag).pEff ∈ kwPEffsOf g o)
    (hlast : ∀ e ∈ kwPEffsOf g o, e ≠ (loseKE o.p.id ts k d tag).pEff →
      CR.before (loseKE o.p.id ts k d tag).pEff e = false)
    (hP : lsAllP g = []) : ∀ x ∈ kwP6 g o, x.1 ≠ k := by
  rw [UNowTie.kwP6_text _ _ hP]
  have := last_prop (UNowTie.st5 g o o.p.id).kwp (kwPEffsOf g o) _ (fun l : List (Nat × Nat) => ∀ x ∈ l, x.1 ≠ k) hL
    (fun l x hx => by
      simp only [KE.pEff, loseKE, List.mem_filter, bne_iff_ne, ne_eq] at hx
      exact hx.2) hlast
  intro x hx
  exact this x (List.mem_filter.mp hx).1

end CR.LoseAbility

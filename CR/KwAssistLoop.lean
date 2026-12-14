import CR.GameValidAllP4
/-!
# 702.132a assist on the loop's castC (R35, GAPS 340)

702.132a: "If the total cost to cast a spell with assist includes a generic mana component, before you
activate mana abilities while casting it, you may choose another player. That player has a chance to
activate mana abilities. ... Before you begin to pay the total cost of the spell, the player you chose
may pay for any amount of the generic mana in the spell's total cost."

On the loop: card data `Rules.assist nm`; the caster's choice (helper, amount) is an input of the game,
the row [spell id = g.fresh, caster, helper, amount] in Game.ext 12 (written here by the input `chooseSA`,
taken through FIn.sa like any recorded choice). castC (GameValidAllP4) then
* refuses the cast unless the amount is at most the generic part of the total cost and the helper's pool
  pays it (`asOK`, inside the cast's `ok`),
* debits the helper's pool (`asGo`, only when the cast goes through) and
* reduces what the caster pays by the same amount (the reduction `k` of `castR`).
OWN CALL (HOLES R35-2): the helper pays from mana already in their pool (the "chance to activate mana
abilities" is the inputs before the cast); the choice is the caster's input, the helper's consent is
their pool paying.
-/
namespace CR.KwAssistLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- the caster pl's choice: helper h pays n generic of the spell about to get id g.fresh -/
def chooseSA (h n : Nat) : SAct :=
  { ok := fun _ _ _ => true,
    e := fun pl g t => if t = 12 then g.ext 12 ++ [[Int.ofNat g.fresh, Int.ofNat pl, Int.ofNat h, Int.ofNat n]] else g.ext t }

/-- the choice is recorded for exactly this spell and caster (when no earlier choice for them stands) -/
theorem choice_read (R : Rules) (g : Game) (pl nm h n : Nat) (ha : R.assist nm = true) (hh : h ≠ pl)
    (hn : (g.ext 12).find? (fun r => r.take 2 == [Int.ofNat g.fresh, Int.ofNat pl]) = none) :
    asOf R ((chooseSA h n).run pl g) pl nm = some (h, n) := by
  unfold asOf; rw [if_pos ha]
  simp only [SAct.run, chooseSA, Nat.add_zero, if_true, List.find?_append, hn, Option.none_or]
  simp [hh]

/-- 702.132a: a card without assist gets no help: the caster pays everything -/
theorem no_assist (R : Rules) (g : Game) (pl nm : Nat) (ha : R.assist nm = false) : asAmt R g pl nm = 0 := by
  unfold asAmt asOf; rw [if_neg (by simp [ha])]; rfl

/-- 702.132a "choose another player": the caster is never their own helper -/
theorem helper_other (R : Rules) (g : Game) (pl nm h n : Nat) (e : asOf R g pl nm = some (h, n)) : h ≠ pl := by
  unfold asOf at e; split at e
  · split at e
    · split at e
      · cases e; assumption
      · cases e
    · cases e
  · cases e

/-- 702.132a "any amount of the generic mana in the spell's total cost": no more than that -/
theorem helper_le_generic (c : CS) (total : Cost) (h n : Nat) (e : asOK c total (some (h, n)) = true) :
    n ≤ total.generic := by
  simp only [asOK, Bool.and_eq_true, decide_eq_true_eq] at e; exact e.1

/-- the helper's pool pays exactly the amount (601.2h): their mana goes down by n -/
theorem helper_pays (c : CS) (h n : Nat) (p : Mana) (hl : h < c.pools.length) (hp : payS c h (asCost n) = some p) :
    (asPools c (some (h, n))).getD h {} = p ∧ p.total + n = (c.pools.getD h {}).total := by
  refine ⟨?_, ?_⟩
  · simp only [asPools, hp]
    simp [List.getD, hl]
  · have := pay_conserves _ _ _ (payS_pay hp)
    simpa [asCost, zeroCost, Mana.total] using this

/-- nobody else's pool changes -/
theorem others_kept (c : CS) (a : Option (Nat × Nat)) (q : Nat) (hq : ∀ x, a = some x → x.1 ≠ q) :
    (asPools c a).getD q {} = c.pools.getD q {} := by
  cases a with
  | none => rfl
  | some x =>
    obtain ⟨h, n⟩ := x
    have hne := hq (h, n) rfl
    simp only [asPools]; split
    · simp [List.getD, List.getElem?_set, hne]
    · rfl

/-- the helper's payment changes only pools: the board, stack and priority are those of the cast -/
theorem go_ps (c : CS) (a : Option (Nat × Nat)) : (asGo c a).ps = c.ps := rfl

end CR.KwAssistLoop

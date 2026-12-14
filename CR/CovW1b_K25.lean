import CR.CovW1_K25
/-!
# W1b K25: clash (701.30a) on the machine

Clash: pl reveals the top card of their library (Game.rvl record shown to all, 701.20), then may put
it on the bottom (their choice, Game.picks (pl, k) = 1) with EffI.arrange; otherwise it stays on top.
Quantified over every game, player and choice.
-/
namespace CR.CovW1b_K25
open CR CR.Gm CR.GameValid CR.CovW1_K25

def revealB (i : Nat) (g : Game) : Game := { g with rvl := g.rvl ++ [(i, none)] }
theorem revealB_book (i : Nat) : BookOnly (revealB i) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 701.30a clash by pl (choice key k) -/
def clashE (pl k : Nat) : EffI :=
  .look (fun g => nthId g pl 0) fun i =>
    .seq (.book (revealB i) (revealB_book i))
      (.look (fun g => g.picks (pl, k)) fun b =>
        if b = 1 then .arrange pl (fun _ o => o.p.id == i) false (fun _ _ => 0) else .book (fun g => g) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

/-- 701.30a: the top card is revealed to all players -/
theorem clash_reveals (pl k : Nat) (g : Game) : (nthId g pl 0, none) ∈ ((clashE pl k).run g).rvl := by
  by_cases hp : g.picks (pl, k) = 1 <;> simp [clashE, EffI.run, revealB, hp, arrObjs]

/-- 701.30a: if the player chooses the bottom, that card goes to the bottom of the library (the rest
keeps its order); otherwise the library is unchanged -/
theorem clash_bottom (pl k : Nat) (g : Game) (hb : g.picks (pl, k) = 1) :
    lib ((clashE pl k).run g) pl =
      (lib g pl).filter (fun o => !(o.p.id == nthId g pl 0)) ++ arrSel g pl (fun o => o.p.id == nthId g pl 0) (fun _ => 0) := by
  have h := arrange_bottom (revealB (nthId g pl 0) g) pl (fun _ o => o.p.id == nthId g pl 0) (fun _ _ => 0)
  simp only [clashE, EffI.run, revealB, hb, ite_true]
  exact h

theorem clash_stays (pl k : Nat) (g : Game) (hb : g.picks (pl, k) ≠ 1) :
    lib ((clashE pl k).run g) pl = lib g pl := by
  simp [clashE, EffI.run, hb, revealB, lib]

end CR.CovW1b_K25

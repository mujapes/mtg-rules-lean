import CR.StartLife
/-!
# 119.1d, 119.1e / 904.5: variant starting life totals (R37) — a LEAF on CR/StartLife

* 119.1d "In a two-player Brawl game, each player's starting life total is 25. In a multiplayer Brawl
  game, each player's starting life total is 30."
* 119.1e "In an Archenemy game, the archenemy's starting life total is 40." 904.5 "Each other player's
  starting life total is 20."
The players of a game started with n seats are the list of StartLife.startPl records; the SBA check reads
them (SB.loses). Theorems: brawl_two, brawl_multi, arch_life, arch_others, and in every case no player
loses at the start (the life totals are positive). (904.13b's shared 60 needs teams: GAPS 343.)
-/
namespace CR.VariantLife
open CR CR.SB CR.StartLife

/-- 119.1d: Brawl starting life by number of players -/
def brawlLife (n : Nat) : Int := if n = 2 then 25 else 30

def brawlStart (n : Nat) : List Pl := List.replicate n (startPl (brawlLife n))

/-- 119.1e/904.5: seat a is the archenemy -/
def archStart (n a : Nat) : List Pl := (List.range n).map fun i => startPl (if i = a then 40 else 20)

/-- THEOREM (119.1d): two-player Brawl: 25 each -/
theorem brawl_two : ∀ p ∈ brawlStart 2, p.life = 25 := by
  intro p hp; unfold brawlStart at hp; rw [List.eq_of_mem_replicate hp]; rfl

/-- THEOREM (119.1d): multiplayer Brawl: 30 each -/
theorem brawl_multi (n : Nat) (h : 2 < n) : ∀ p ∈ brawlStart n, p.life = 30 := by
  intro p hp; unfold brawlStart at hp; rw [List.eq_of_mem_replicate hp]
  simp [startPl, brawlLife, show n ≠ 2 by omega]

/-- THEOREM (119.1e): the archenemy starts with 40 life -/
theorem arch_life (n a : Nat) (h : a < n) : ((archStart n a)[a]?).map (·.life) = some 40 := by
  simp [archStart, List.getElem?_map, List.getElem?_range h, startPl]

/-- THEOREM (904.5): each other player starts with 20 -/
theorem arch_others (n a i : Nat) (h : i < n) (hi : i ≠ a) : ((archStart n a)[i]?).map (·.life) = some 20 := by
  simp [archStart, List.getElem?_map, List.getElem?_range h, startPl, hi]

/-- THEOREM (119.1d/e with 704.5a): no player of these games loses in the first SBA check -/
theorem brawl_no_loss (n : Nat) : (brawlStart n).any loses = false := by
  apply no_player_loses; unfold brawlLife; split <;> decide

theorem arch_no_loss (n a : Nat) : (archStart n a).any loses = false := by
  simp only [archStart, List.any_map, List.any_eq_false, Function.comp]
  intro i _; by_cases hi : i = a <;> simp [hi, start_no_loss 40 (by decide), start_no_loss 20 (by decide)]

end CR.VariantLife

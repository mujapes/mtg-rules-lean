import CR.GameRules
/-!
# 509.1b/c in the whole-game loop: menace, "can't block", "must be blocked if able"

Block effects as data for the declaration gate (`DeclGate`):
* 702.111b menace: a restriction, "can't be blocked except by two or more creatures";
* "c can't block": a restriction;
* "a must be blocked if able" (509.1c): a requirement.

THEOREMS
* `blocked_max`      : if some legal block declaration obeys every requirement, the accepted one does;
* `menace_kept`      : every menace attacker ends up blocked by no creature or by two or more;
* `cant_block_kept`  : a creature that can't block never blocks;
* `lure_menace`      : the consistency pair "must be blocked" vs menace: an accepted declaration
                       with fewer than two blockers on a menace attacker leaves it unblocked,
                       lure or not (restriction wins, 101.2);
* `lure_menace_one`  : strong form: at most one creature able to block it (509.1a) -> unblocked;
* `lure_when_possible`: if a legal declaration blocks it (and obeys every requirement), the
                       accepted one does.
-/
namespace CR.BlockGame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.DeclGate

def blockersOn (B : BDecl) (a : Nat) : Nat := (B.filter (·.2 == a)).length

/-- 702.111b over a declaration -/
def menaceR (ms : List Nat) (B : BDecl) : Bool := ms.all fun a => blockersOn B a == 0 || 2 ≤ blockersOn B a
def cantBlockR (cs : List Nat) (B : BDecl) : Bool := !B.any fun b => cs.contains b.1
def mustBeBlocked (a : Nat) (B : BDecl) : Bool := B.any (·.2 == a)

/-- the block effects of a state: menace attackers, creatures that can't block, lure targets -/
def withBlocks (D : DRules) (menace cantB lure : FC → List Nat) : DRules :=
  { D with bRestr := fun s B => D.bRestr s B && menaceR (menace s) B && cantBlockR (cantB s) B,
           bReqs := fun s => D.bReqs s ++ (lure s).map mustBeBlocked }

/-- THEOREM (509.1c): blocks obey as many requirements as possible -/
theorem blocked_max (D : DRules) (s : FC) (B c : BDecl) (h : gate D s (.block B) = true)
    (hc : c ∈ blkCands s) (hl : D.bRestr s c = true)
    (hall : Req.count (D.bReqs s) c = (D.bReqs s).length) :
    Req.count (D.bReqs s) B = (D.bReqs s).length :=
  Req.all_if_possible _ _ _ _ _ (gate_blk h).2 hc hl hall

theorem restr_of (D : DRules) (menace cantB lure : FC → List Nat) (s : FC) (B : BDecl)
    (h : gate (withBlocks D menace cantB lure) s (.block B) = true) :
    D.bRestr s B = true ∧ menaceR (menace s) B = true ∧ cantBlockR (cantB s) B = true := by
  have := (accepted_legal (withBlocks D menace cantB lure) s [] B).2 h
  simp only [withBlocks, Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- THEOREM (702.111b): menace attackers are blocked by none or by two or more -/
theorem menace_kept (D menace cantB lure) (s : FC) (B : BDecl)
    (h : gate (withBlocks D menace cantB lure) s (.block B) = true) :
    ∀ a ∈ menace s, blockersOn B a = 0 ∨ 2 ≤ blockersOn B a := by
  have hm := (restr_of D menace cantB lure s B h).2.1
  intro a ha
  have := List.all_eq_true.mp hm a ha
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this

/-- THEOREM: a creature that can't block never blocks -/
theorem cant_block_kept (D menace cantB lure) (s : FC) (B : BDecl)
    (h : gate (withBlocks D menace cantB lure) s (.block B) = true) :
    ∀ b ∈ B, b.1 ∉ cantB s := by
  have hc := (restr_of D menace cantB lure s B h).2.2
  simp only [cantBlockR, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hc
  intro b hb hm; exact absurd hm (by simpa using hc b hb)

/-- THEOREM (101.2 consistency pair, 509.1c vs 702.111b): a menace attacker that "must be
blocked if able" gets two or more blockers or none: one lone blocker is never accepted -/
theorem lure_menace (D menace cantB lure) (s : FC) (B : BDecl) (a : Nat)
    (hm : a ∈ menace s) (hone : blockersOn B a ≤ 1)
    (h : gate (withBlocks D menace cantB lure) s (.block B) = true) :
    mustBeBlocked a B = false := by
  have := menace_kept D menace cantB lure s B h a hm
  have h0 : blockersOn B a = 0 := by omega
  simp only [blockersOn, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
  simp only [mustBeBlocked, List.any_eq_false]
  intro x hx; simpa using h0 x hx

/-- THEOREM (509.1c): "must be blocked" is obeyed whenever some legal declaration obeys it and
every other requirement -/
theorem lure_when_possible (D menace cantB lure) (s : FC) (B c : BDecl) (a : Nat) (ha : a ∈ lure s)
    (h : gate (withBlocks D menace cantB lure) s (.block B) = true)
    (hc : c ∈ blkCands s) (hl : (withBlocks D menace cantB lure).bRestr s c = true)
    (hall : Req.count ((withBlocks D menace cantB lure).bReqs s) c =
      ((withBlocks D menace cantB lure).bReqs s).length) :
    mustBeBlocked a B = true := by
  have hm := blocked_max _ s B c h hc hl hall
  unfold Req.count at hm
  apply List.length_filter_eq_length_iff.mp hm
  simp only [withBlocks, List.mem_append, List.mem_map]
  exact Or.inr ⟨a, ha, rfl⟩

theorem sublist_of_subsets {α : Type} : ∀ (l B : List α), B ∈ subsets l → B.Sublist l
  | [], B, h => by simp [subsets] at h; subst h; exact List.Sublist.slnil
  | x :: xs, B, h => by
    simp only [subsets, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨C, hC, rfl⟩
    · exact (sublist_of_subsets xs B h).cons x
    · exact (sublist_of_subsets xs C hC).cons₂ x

/-- THEOREM (101.2 pair, strong form): a menace attacker that at most one creature could block
(509.1a) is never blocked, even if it must be blocked if able -/
theorem lure_menace_one (D menace cantB lure) (s : FC) (B : BDecl) (a : Nat)
    (hm : a ∈ menace s) (hone : ((blkPairs s).filter (·.2 == a)).length ≤ 1)
    (h : gate (withBlocks D menace cantB lure) s (.block B) = true) :
    mustBeBlocked a B = false := by
  have candidate := (gate_blk h).1
  rw [blkCands_eq_filtered_subsets] at candidate
  have hsub := sublist_of_subsets _ _ (List.mem_filter.mp candidate).1
  have hle : blockersOn B a ≤ 1 :=
    Nat.le_trans ((hsub.filter (·.2 == a)).length_le) hone
  exact lure_menace D menace cantB lure s B a hm hle h

end CR.BlockGame

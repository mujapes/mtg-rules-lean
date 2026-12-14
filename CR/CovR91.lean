import CR.RandomLoop
import CR.GameBlock
/-!
# R91: rules on the Game fields added by the R91 hub batch (goad, dstore, blkd) and on the
existing die input (Game.dieO, CR.RandomLoop). All effects are `.book` (BookOnly) on the real loop.
-/
namespace CR.CovR91
open CR CR.Gm CR.GameValid CR.RandomLoop

/-! ## 701.15 goad -/

/-- 701.15a: player p goads creature c now (turn tag = cleanups so far) -/
def goadG (c p : Nat) (g : Game) : Game := { g with goad := g.goad ++ [(c, p, g.cleanups)] }
theorem goadG_book (c p : Nat) : BookOnly (goadG c p) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
def goadE (c p : Nat) : EffI := .book (goadG c p) (goadG_book c p)


def goaded (g : Game) (c : Nat) : Bool := g.goad.any (fun e => e.1 == c)
def goaders (g : Game) (c : Nat) : List Nat := (g.goad.filter (fun e => e.1 == c)).map (fun e => e.2.1)

/-- 701.15a: after the effect resolves the creature is goaded, and nothing else in the game changed
(objects, players, ids) -/
theorem goad_sets (c p : Nat) (g : Game) :
    goaded ((goadE c p).run g) c = true ∧ ((goadE c p).run g).objs = g.objs ∧
      ((goadE c p).run g).pls = g.pls := by
  refine ⟨?_, rfl, rfl⟩; simp [goaded, goadE, EffI.run, goadG]

/-- 701.15a: when the goading player's next turn begins, the goad it made ends -/
theorem goad_ends (c p : Nat) (g : Game) (h : ∀ e ∈ g.goad, e.1 = c → e.2.1 = p) :
    goaded (goadEnd p g) c = false := by
  simp only [goaded, goadEnd, List.any_eq_false, List.mem_filter]
  intro e ⟨he, hp⟩ hc; simp at hc; have := h e he hc; simp [this] at hp

/-- 701.15a: another player's turn does not end p's goad -/
theorem goad_stays (c p q : Nat) (g : Game) (hq : q ≠ p) :
    goaded (goadEnd q (goadG c p g)) c = true := by
  simp [goaded, goadEnd, goadG, List.any_eq_true]; exact Or.inr (Ne.symm hq)

/-- 701.15c: a creature goaded by two players has both as goaders (each adds its own requirement) -/
theorem goad_multi (c p q : Nat) (g : Game) :
    goaders ((goadE c q).run ((goadE c p).run g)) c = goaders g c ++ [p, q] := by
  simp [goaders, goadE, EffI.run, goadG, List.filter_append]

/-! ## 706 dice (input Game.dieO, counter Game.nRand) -/

/-- 706.1: rolling an s-sided die gives one of its faces 1..s (for an input respecting the die) and
nothing but the random counter changes -/
theorem roll_is_face (s : Nat) (hs : 0 < s) (k : Nat → EffI) (g : Game) (h : DieOK g) :
    (roll s k).run g = (k (face s g)).run (bump g) ∧ 1 ≤ face s g ∧ face s g ≤ s := by
  have := roll_face g h s hs; exact ⟨rfl, this.1, this.2⟩

/-- 706.8a: store the result of a die roll on permanent i: kind of die and value -/
def storeG (i s r : Nat) (g : Game) : Game := { g with dstore := g.dstore ++ [(i, s, r)] }
theorem storeG_book (i s r : Nat) : BookOnly (storeG i s r) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
def storeE (i s : Nat) : EffI := roll s (fun r => .book (storeG i s r) (storeG_book i s r))

def stored (g : Game) (i : Nat) : List (Nat × Nat) :=
  (g.dstore.filter (fun e => e.1 == i)).map (fun e => e.2)

/-- 706.8a: rolling and storing notes the die kind and the natural result on that permanent -/
theorem store_notes (i s : Nat) (g : Game) :
    stored ((storeE i s).run g) i = stored g i ++ [(s, g.dieO g.nRand s)] := by
  simp [stored, storeE, roll, EffI.run, storeG, bump, face, List.filter_append]

/-- 706.8b: reroll stored result (s, v) of permanent i: roll the same kind of die; the old result
stops being stored and the new one is stored -/
def rerollG (i s v r : Nat) (g : Game) : Game := { g with dstore := g.dstore.erase (i, s, v) ++ [(i, s, r)] }
theorem rerollG_book (i s v r : Nat) : BookOnly (rerollG i s v r) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
def rerollE (i s v : Nat) : EffI := roll s (fun r => .book (rerollG i s v r) (rerollG_book i s v r))

/-- 706.8b: the reroll uses the noted kind of die and replaces exactly one copy of the old result;
the stored results of other permanents are untouched -/
theorem reroll_replaces (i s v j : Nat) (g : Game) (hj : j ≠ i) :
    ((rerollE i s v).run g).dstore = g.dstore.erase (i, s, v) ++ [(i, s, g.dieO g.nRand s)] ∧
      stored ((rerollE i s v).run g) j = stored g j := by
  refine ⟨rfl, ?_⟩
  simp only [stored, rerollE, roll, EffI.run, rerollG, bump, face, List.filter_append]
  have hn : ((i, s, g.dieO g.nRand s) : Nat × Nat × Nat).1 ≠ j := Ne.symm hj
  simp [hn]
  induction g.dstore with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = (i, s, v)
    · subst ha; simp [List.erase_cons_head, Ne.symm hj]
    · rw [List.erase_cons_tail (by simpa using ha)]; simp only [List.filter_cons]; split <;> simp [ih]

/-! ## 509.1h blocked status -/

/-- 509.1h: the status the declaration fixes for each attacker (blocked iff a blocker was declared for it) -/
def blkStatus (fb : FB) : List (Nat × Bool) :=
  fb.fa.attackers.map (fun a => (a, fb.blocks.any (fun b => b.2 == a)))
def recBlkG (fb : FB) (g : Game) : Game := { g with blkd := blkStatus fb }
theorem recBlkG_book (fb : FB) : BookOnly (recBlkG fb) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 509.1h: after a legal block declaration, each attacker's recorded status is "blocked" exactly
when one or more of the declared blockers block it -/
theorem blocked_iff (r : Decl.Rules (Nat × Nat)) (dp : Nat) (fb : FB) (B : List (Nat × Nat))
    (hc : canBlock fb = true) (hl : Decl.legal r (eligibleB fb.fa.fs.ps.s.g dp fb.fa.attackers) B = true)
    (g : Game) (a : Nat) (ha : a ∈ fb.fa.attackers) :
    (a, B.any (fun b => b.2 == a)) ∈ (recBlkG (declareB r dp fb B) g).blkd := by
  simp only [recBlkG, blkStatus, declareB, hc, hl, Bool.and_self, ite_true]
  exact List.mem_map.2 ⟨a, ha, rfl⟩

end CR.CovR91

import CR.GameValidStackP4
/-!
# "Sacrifice N [kind] you control" as an activation cost (R32, item 3) — a LEAF on Ab.sacO

The loop's activation (GameActivate.actBf) pays a `sacO` cost part by sacrificing the chosen
permanents cs (701.21a: each goes to its owner's graveyard, a finality counter exiles it instead,
indestructible doesn't stop it; a token ceases to exist at once, HOLES R29-1), after checking
`sacOOK`: the card's condition on the chosen objects, no duplicates, each one a permanent the payer
controls on the battlefield, none of them the source. Every activation invariant is proved once for
`sacAll`. This module gives the common card-data conditions and their rules.

* sacN n q: exactly n chosen permanents, each with property q ("a creature", "two artifacts")
* sacOOK_ctrl (701.21a "you control"): a permanent another player controls can't be sacrificed for it
* sacOOK_src ("another"): the source can't be among them
* sacOOK_count: exactly n
* sacAll_gone: after paying, a sacrificed permanent is no longer on the battlefield as that object
  (the old id leaves the battlefield, 400.7)
-/
namespace CR.CostSacOther
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- card data: "sacrifice n permanents with property q" -/
def sacN (n : Nat) (q : GO → Bool) : Game → Nat → Nat → List Nat → Bool := fun g _ _ cs =>
  cs.length == n && cs.all fun i => (findBf g i).any q

theorem sacOOK_ctrl (a : Ab) (g : Game) (pl src : Nat) (cs : List Nat) (q) (ha : a.sacO = some q)
    (i : Nat) (hi : i ∈ cs) (o : GO) (hf : findBf g i = some o) (hc : o.p.ctrl ≠ pl) : sacOOK a g pl src cs = false := by
  unfold sacOOK; rw [ha]
  have : (cs.all fun i => i != src && (findBf g i).any (·.p.ctrl == pl)) = false :=
    List.all_eq_false.mpr ⟨i, hi, by simp [hf, hc]⟩
  simp [this]

theorem sacOOK_src (a : Ab) (g : Game) (pl src : Nat) (cs : List Nat) (q) (ha : a.sacO = some q) (hi : src ∈ cs) :
    sacOOK a g pl src cs = false := by
  unfold sacOOK; rw [ha]
  have : (cs.all fun i => i != src && (findBf g i).any (·.p.ctrl == pl)) = false :=
    List.all_eq_false.mpr ⟨src, hi, by simp⟩
  simp [this]

theorem sacOOK_count (a : Ab) (g : Game) (pl src : Nat) (cs : List Nat) (n : Nat) (q : GO → Bool)
    (ha : a.sacO = some (sacN n q)) (h : sacOOK a g pl src cs = true) : cs.length = n := by
  unfold sacOOK at h; rw [ha] at h
  simp only [Option.all_some, sacN, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

/-- THEOREM (701.21a, 400.7): after the cost is paid, the old object of a sacrificed permanent is not on the battlefield -/
theorem sacSelf_gone (g : Game) (i : Nat) (o : GO) (ho : findBf g i = some o) (hv : Valid12 g) (h93 : g.ext 93 = []) :
    findBf (sacSelf g i true) i = none := by
  have hm := List.mem_of_find?_eq_some ho
  have hp := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hlt := hv.1 o hm
  have hfr : g.fresh ≠ i := by omega
  simp only [sacSelf, ho, Game.costZ_nil _ _ _ h93]
  apply List.find?_eq_none.mpr
  intro x hx
  have hx' : x ∈ (moveBf g i (finZ o)).objs := (List.mem_filter.mp hx).1
  have := CR.Gm.move_old_gone g i (finZ o) o ho hfr x hx'
  simp [this]

end CR.CostSacOther

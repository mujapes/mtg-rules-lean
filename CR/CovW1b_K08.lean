import CR.ObjectNames
import CR.GameValidP3
/-!
# W1b K08: "choose a card name" on the machine (201.4, 709.4a, 710.5, 712.16, 713.9, 716.5, 721.5, 723.5)

A name choice is the loop's own choice effect `EffI.choose pl k false d N feas go` (608.2d: the player's
pick, Game.picks, if it is legal now; otherwise the first legal option): the options are name codes
< N and `feas` says which are legal. The legality is `nameQ orc q`: the name of a face of a card in
the Oracle card reference `orc` (card data: card objects with their printed sets of characteristics
GO.nrm/GO.alt/GO.lay; tokens are not cards) whose characteristics have the required quality q.
The faces a card offers (`faces`): a split card offers each half and not the combined set (201.4b,
709.4a); every other card offers its normal set and each alternative set: a flip card's alternative
(201.4c, 710.5), the back face of a double-faced card (201.4d, 712.16), the combined back face of a
meld pair (201.4e, 713.9: card data puts it in alt), the inset frame of an adventurer/omen/preparation
card (201.4f, 716.5, 721.5, 723.5). Quantified over every game, reference, quality, pick and option.
-/
namespace CR.CovW1b_K08
open CR CR.Gm CR.GameValid

/-- the printed sets of characteristics a card offers to a name choice -/
def faces (o : GO) : List SB.Perm :=
  (if o.lay == Lay.split || o.lay == Lay.fuse then [] else [o.nrm.getD o.p]) ++ o.alt

/-- 201.4/201.4a: n is the name of a card in the Oracle reference whose face with that name has q -/
def nameQ (orc : List GO) (q : SB.Perm → Bool) (n : Nat) : Bool :=
  orc.any fun o => !o.token && (faces o).any (fun f => f.name == n && q f)

/-- "choose a card name [with quality q]", then go on with the chosen name -/
def chooseName (pl k : Nat) (orc : List GO) (q : SB.Perm → Bool) (d N : Nat) (go : Nat → EffI) : EffI :=
  .choose pl k false d N (fun _ n => nameQ orc q n) go

/-- 201.4g: after a player chooses a name, the continuation can still
display the chosen name and match any object with an interchangeable name. -/
def chooseMatchingName (pl k : Nat) (orc : List GO) (q : SB.Perm → Bool) (d N : Nat)
    (go : Nat → (Game → GO → Bool) → EffI) : EffI :=
  chooseName pl k orc q d N fun chosen =>
    go chosen (fun g o => CR.ObjectNames.named g o chosen)

/-- SCHEMA 201.4 / 201.4a: whenever some legal name exists among the options, the effect goes on with a
legal name: the name of a face of a (non-token) Oracle card, and that face has the quality asked for -/
theorem chosen_legal (pl k : Nat) (orc : List GO) (q : SB.Perm → Bool) (d N : Nat) (go : Nat → EffI) (g : Game)
    (hex : ∃ n < N, nameQ orc q n = true) :
    ∃ m, (chooseName pl k orc q d N go).run g = (go m).run g ∧ nameQ orc q m = true := by
  show ∃ m, (go (pickC g pl k false d N (fun _ n => nameQ orc q n))).run g = (go m).run g ∧ _
  refine ⟨_, rfl, ?_⟩
  unfold pickC
  split
  · rename_i h; simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  · obtain ⟨n, hn, hq⟩ := hex
    have : ((List.range N).find? (fun n => nameQ orc q n)).isSome := by
      rw [List.find?_isSome]; exact ⟨n, List.mem_range.mpr hn, hq⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp this
    rw [hm]; exact List.find?_some hm

theorem chosen_name_expands (pl k : Nat) (orc : List GO) (q : SB.Perm → Bool) (d N : Nat)
    (go : Nat → (Game → GO → Bool) → EffI) (g : Game)
    (legal : ∃ n < N, nameQ orc q n = true) :
    ∃ name, nameQ orc q name = true ∧
      (chooseMatchingName pl k orc q d N go).run g =
        (go name (fun board o => CR.ObjectNames.named board o name)).run g := by
  obtain ⟨name, ran, accepted⟩ :=
    chosen_legal pl k orc q d N (fun name => go name (fun board o => CR.ObjectNames.named board o name)) g legal
  exact ⟨name, accepted, ran⟩

/-- SCHEMA 201.4b-f, 709.4a, 710.5, 712.16, 713.9, 716.5, 721.5, 723.5: the player may choose the name of
any face a card offers (a half of a split card, the flip alternative, the back face, the combined back
face of a meld pair, the inset adventure/omen/prepare frame): if they pick it, the effect goes on with it -/
theorem pick_face_honored (pl k : Nat) (orc : List GO) (q : SB.Perm → Bool) (d N : Nat) (go : Nat → EffI) (g : Game)
    (o : GO) (ho : o ∈ orc) (ht : o.token = false) (f : SB.Perm) (hf : f ∈ faces o) (hq : q f = true)
    (hp : g.picks (pl, k) = f.name) (hN : f.name < N) :
    (chooseName pl k orc q d N go).run g = (go f.name).run g := by
  have hlegal : nameQ orc q f.name = true := by
    simp only [nameQ, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨o, ho, by simp [ht], f, hf, rfl, hq⟩
  show (go (pickC g pl k false d N (fun _ n => nameQ orc q n))).run g = _
  unfold pickC; rw [hp, if_pos (by simp [hN, hlegal])]

/-- every alternative set of characteristics a card prints is offered (flip, back face, meld combined
back face, inset frames, split halves) -/
theorem alt_offered (o : GO) (f : SB.Perm) (h : f ∈ o.alt) : f ∈ faces o := by
  unfold faces; exact List.mem_append_right _ h

/-- a card that is not split offers its normal set too (the front face, the unflipped card, the
creature of an adventurer card) -/
theorem normal_offered (o : GO) (h : (o.lay == Lay.split || o.lay == Lay.fuse) = false) : o.nrm.getD o.p ∈ faces o := by
  unfold faces; rw [h]; simp

/-- 201.4b / 709.4a ("one of those names and not both"): a split card does not offer its combined
normal set, so a name that only the combined set of split cards has is never legal -/
theorem split_combined_not_offered (o : GO) (h : (o.lay == Lay.split || o.lay == Lay.fuse) = true) :
    faces o = o.alt := by
  unfold faces; rw [h]; simp

/-- 201.4: a token's name is never legal unless a card in the reference has it -/
theorem token_not_offered (orc : List GO) (q : SB.Perm → Bool) (n : Nat)
    (h : ∀ o ∈ orc, o.token = false → ∀ f ∈ faces o, f.name ≠ n) : nameQ orc q n = false := by
  simp only [nameQ, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and, Bool.not_eq_true']
  intro o ho hn hf
  obtain ⟨f, hf, he⟩ := List.any_eq_true.mp hf
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact absurd he.1 (h o ho hn f hf)

end CR.CovW1b_K08

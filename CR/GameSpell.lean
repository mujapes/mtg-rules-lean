import CR.Game
/-!
# Spell resolution on the combined game (608.2n, 608.3, 400.7)

* 608.3  a permanent spell resolving becomes a permanent: it moves stack -> battlefield
         (a new object, 400.7, with a zone event; its controller = the spell's controller)
* 608.2n an instant or sorcery: its effect happens, then it is put into its owner's
         graveyard (also a new object + event)
Card data: `perm : Nat → Bool` (by card id) says whether it is a permanent card.
-/
namespace CR.Gm

def findStack (g : Game) (i : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == i && o.zone == .stack

/-- move object `o` to zone `z` as a new object (400.7) with an event. -/
def moveTo (g : Game) (o : GO) (z : Zone) : Game :=
  { g with objs := g.objs.filter (fun x => x.p.id != o.p.id) ++
                   [{ o with zone := z, p := (({ o.p with id := g.fresh, ctrl := zctl o z }).setF SB.Flag.sick).printed }],
           fresh := g.fresh + 1,
           evs := g.evs ++ [.zone o.p.id g.fresh o.zone z] }

def finishSpell (perm : Nat → Bool) (g : Game) (i : Nat) : Game :=
  match findStack g i with
  | none => g
  | some o => moveTo g o (if perm o.p.name then .battlefield else .graveyard)

theorem find_mem {β} (l : List β) (p : β → Bool) (x : β) (h : l.find? p = some x) : x ∈ l ∧ p x = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- 608.3: a permanent spell ends up on the battlefield as a new object with a fresh id. -/
theorem perm_spell_enters (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO)
    (hf : findStack g i = some o) (hp : perm o.p.name = true) :
    { o with zone := .battlefield, p := (({ o.p with id := g.fresh }).setF SB.Flag.sick).printed } ∈ (finishSpell perm g i).objs ∧
    Event.zone i g.fresh .stack .battlefield ∈ (finishSpell perm g i).evs := by
  have ⟨_, hpo⟩ := find_mem _ _ _ hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpo
  unfold finishSpell; rw [hf]; simp only [hp, if_true, moveTo]
  refine ⟨by simp [hpo.2], ?_⟩
  rw [hpo.1, hpo.2]; simp

/-- 608.2n: an instant/sorcery goes to the graveyard, with an event. -/
theorem nonperm_to_gy (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO)
    (hf : findStack g i = some o) (hp : perm o.p.name = false) :
    Event.zone i g.fresh .stack .graveyard ∈ (finishSpell perm g i).evs := by
  have ⟨_, hpo⟩ := find_mem _ _ _ hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpo
  unfold finishSpell; rw [hf]; simp only [hp, moveTo]
  rw [hpo.1, hpo.2]; simp

/-- 400.7: after resolution nothing with the spell's old id is left. -/
theorem old_gone (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o)
    (hv : ∀ x ∈ g.objs, x.p.id < g.fresh) :
    ∀ x ∈ (finishSpell perm g i).objs, x.p.id ≠ i := by
  have ⟨hm, hpo⟩ := find_mem _ _ _ hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpo
  unfold finishSpell; rw [hf]; simp only [moveTo]
  intro x hx; simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨_, hne⟩ | rfl
  · rw [← hpo.1]; simpa using hne
  · have := hv o hm; rw [hpo.1] at this; simp; omega

end CR.Gm

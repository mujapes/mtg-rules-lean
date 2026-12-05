import CR.AttackTgt
/-!
# 702.141 encore / 702.116 myriad: one token copy per opponent, each attacking that opponent
* encore: for each opponent, create a token copy that attacks that opponent this turn if able;
  they gain haste; sacrifice them at the beginning of the next end step
* myriad: whenever it attacks, for each opponent OTHER than the defending player, create a token
  copy tapped and attacking that player (or a planeswalker they control); exile at end of combat
Tokens "attacking" from creation were never declared (508.4): no attack triggers for them.
-/
namespace CR.Enc
open CR

/-- encore: token i attacks opponent i -/
def encore (opps : List Nat) (fresh : Nat) : List (Nat × ATgt) :=
  (opps.zip (List.range opps.length)).map fun (p, i) => (fresh + i, .pl p)

/-- myriad: skip the defending player -/
def myriad (opps : List Nat) (defender fresh : Nat) : List (Nat × ATgt) :=
  encore (opps.filter (· != defender)) fresh

theorem encore_count (opps : List Nat) (f : Nat) : (encore opps f).length = opps.length := by
  simp [encore]

/-- every opponent gets exactly the tokens aimed at them, and they're all opponents -/
theorem encore_targets (opps : List Nat) (f : Nat) (a : Nat) (t : ATgt) (h : (a, t) ∈ encore opps f) :
    ∃ p ∈ opps, t = .pl p := by
  simp only [encore, List.mem_map] at h
  obtain ⟨⟨p, i⟩, hm, he⟩ := h
  simp at he; exact ⟨p, (List.of_mem_zip hm).1, he.2.symm⟩

theorem myriad_not_defender (opps : List Nat) (d f a : Nat) (t : ATgt) (h : (a, t) ∈ myriad opps d f) :
    t ≠ .pl d := by
  obtain ⟨p, hp, rfl⟩ := encore_targets _ f a t h
  simp at hp; intro e; injection e with e; exact hp.2 e

theorem myriad_count (opps : List Nat) (d f : Nat) (hd : d ∈ opps) (hn : opps.Nodup) :
    (myriad opps d f).length + 1 = opps.length := by
  simp only [myriad, encore_count]
  exact key opps hd hn
where
  key : ∀ (l : List Nat), d ∈ l → l.Nodup → (l.filter (· != d)).length + 1 = l.length
  | [], h, _ => by cases h
  | x :: xs, h, hn => by
    have hn' := List.nodup_cons.mp hn
    by_cases hx : x = d
    · subst hx
      have : xs.filter (· != x) = xs := List.filter_eq_self.mpr (by intro y hy; simp; intro e; exact hn'.1 (e ▸ hy))
      simp [this]
    · have hd' : d ∈ xs := by rcases List.mem_cons.mp h with e | e; exact absurd e.symm hx; exact e
      have := key xs hd' hn'.2
      simp [hx]; omega
end CR.Enc

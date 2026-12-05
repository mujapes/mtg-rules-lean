/-! Hole 78 (613.7a timestamp ties). Proposed reword: same-timestamp effects apply
in the order their source text appears on the object; granted abilities follow
printed text. Claim: with that tie-break, the application order is a strict total
order on distinct effects, so the result of applying effects is unique. -/

structure Eff where
  layer : Nat      -- 1..7 with sublayers encoded (1a=10, 1b=11, ..., 7d=74)
  ts    : Nat      -- timestamp (613.7)
  pos   : Nat      -- text position on source object (reword); granted = printed count + k
  id    : Nat      -- object/ability identity; distinct effects have distinct (ts,pos,id)
deriving DecidableEq, Repr

/-- Lexicographic order: layer, then timestamp, then text position (reword), then id. -/
def before (a b : Eff) : Prop :=
  a.layer < b.layer ∨ (a.layer = b.layer ∧ (a.ts < b.ts ∨ (a.ts = b.ts ∧
  (a.pos < b.pos ∨ (a.pos = b.pos ∧ a.id < b.id)))))

theorem eff_ext {a b : Eff} (h1 : a.layer = b.layer) (h2 : a.ts = b.ts)
    (h3 : a.pos = b.pos) (h4 : a.id = b.id) : a = b := by
  cases a; cases b; simp_all

/-- Totality: any two distinct effects are strictly ordered one way or the other. -/
theorem before_total (a b : Eff) (h : a ≠ b) : before a b ∨ before b a := by
  unfold before
  by_cases h1 : a.layer = b.layer
  · by_cases h2 : a.ts = b.ts
    · by_cases h3 : a.pos = b.pos
      · have h4 : a.id ≠ b.id := fun e => h (eff_ext h1 h2 h3 e)
        omega
      · omega
    · omega
  · omega

theorem before_irrefl (a : Eff) : ¬ before a a := by
  unfold before; omega

theorem before_trans {a b c : Eff} : before a b → before b c → before a c := by
  unfold before; omega

/-- Without the reword the rules' order is only (layer, ts): two different effects
on one object can tie, so 613.7 alone does not determine the order. -/
example : ∃ a b : Eff, a ≠ b ∧ a.layer = b.layer ∧ a.ts = b.ts :=
  ⟨⟨6, 5, 0, 1⟩, ⟨6, 5, 1, 1⟩, by decide, rfl, rfl⟩

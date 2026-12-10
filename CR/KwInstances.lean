import CR.Keywords
/-!
# Multiple instances of a keyword: ONE rule for "redundant", ONE for "each separately" (R31)

The loop stores static keywords as flag bits (Perm.kw, layer 6 via kw6 = chars over `|||` grants),
parameterised ones as (keyword, parameter) entries read through `any` (Perm.kwp, kwP6: landwalk,
protection, hexproof, ward), and triggered keywords as one trigger pattern per instance (Keywords.kwPats).
So the CR's two recurring sub-rules are two theorems, quantified over every keyword:

* `flag_redundant`, `grant_redundant`, `param_redundant`: "Multiple instances of X on the same
  object are redundant": 702.2f deathtouch, 702.3c defender, 702.4e double strike, 702.7d first strike,
  702.8b flash, 702.9c flying, 702.10d haste, 702.11h hexproof (same quality), 702.12c
  indestructible, 702.13c intimidate, 702.14e landwalk (same kind), 702.15f lifelink, 702.16m protection
  (same quality), 702.17c reach, 702.18b shroud, 702.19g trample, 702.20c vigilance, 702.22m banding,
  702.26p phasing, 702.28c shadow, 702.31c horsemanship, 702.36c fear, 702.80d wither, 702.90f infect,
  702.111c menace, 702.118c skulk; on spells 702.51d convoke, 702.61c split second, 702.66c delve,
  702.88c rebound, 702.126c improvise, 702.155c read ahead (a cast-permission/flag read by `has`)
* `trig_separately`, `trig_count`: "If [it] has multiple instances of X, each triggers separately":
  702.38b amplify, 702.39b provoke, 702.43b modular, 702.58b graft, 702.63c vanishing, 702.68b frenzy,
  702.69b gravestorm, 702.86b annihilator, 702.91b battle cry, 702.100d evolve, 702.101b extort,
  702.105b dethrone, 702.116b myriad, 702.121b melee, 702.123b fabricate, 702.130b afflict,
  702.134b mentor, 702.135b afterlife, 702.136b riot, 702.149b training, 702.154d enlist
-/
namespace CR.KwInstances
open CR CR.Gm

/-- THEOREM (redundant flags): another instance of a static keyword already present changes nothing -/
theorem flag_redundant (b : Nat) (ks : List Kw) (h : Kw.flag b ∈ ks) : kwBits (.flag b :: ks) = kwBits ks := by
  have hb := kwBits_has ks b h
  simp only [kwBits]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : b = i
  · subst hi; simp [hb]
  · simp [hi]

/-- THEOREM (redundant, layer 6): a grant of a keyword the object already has leaves its keyword
value unchanged (each layer-6 grant is `(· ||| 2^b)`, 613.1f) -/
theorem grant_redundant (x b : Nat) (h : x.testBit b = true) : x ||| 2 ^ b = x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : b = i
  · subst hi; simp [h]
  · simp [hi]

/-- THEOREM (redundant, any number of grants): granting the same bit twice = once -/
theorem grant_twice (x b : Nat) : (x ||| 2 ^ b) ||| 2 ^ b = x ||| 2 ^ b := by
  rw [Nat.or_assoc, Nat.or_self]

/-- THEOREM (702.11h/702.14e/702.16m same quality): parameterised instances are read through `any`,
so a second identical (keyword, parameter) entry changes no answer -/
theorem param_redundant (l : List (Nat × Nat)) (e : Nat × Nat) (he : e ∈ l) (f : Nat × Nat → Bool) :
    (e :: l).any f = l.any f := by
  by_cases h : f e = true
  · have : l.any f = true := List.any_eq_true.mpr ⟨e, he, h⟩
    simp [h, this]
  · simp [h]

/-- THEOREM (each triggers separately): n instances of a triggered keyword are n trigger patterns -/
theorem trig_count (p : GPat) (n : Nat) : (kwPats (List.replicate n (.trig p))).length = n := kwPats_replicate p n

theorem trig_separately (p : GPat) (n : Nat) : kwPats (List.replicate n (.trig p)) = List.replicate n p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, kwPats, ih]

/-- the instances of other keywords do not change the count of these -/
theorem trig_append (ks ls : List Kw) : kwPats (ks ++ ls) = kwPats ks ++ kwPats ls := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp [kwPats, ih]

end CR.KwInstances

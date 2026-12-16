/-!
# 607 Linked abilities — one ledger for every kind (607.2a–q)

Two abilities of one object are linked when the second refers to what the first did: the cards it
exiled (607.2a/b/q), the objects it put onto the battlefield (607.2c), the value chosen
(607.2d/f/m/p), information noted (607.2e), a cost paid (607.2g/i/j). All kinds are one rule:
what the first ability does is recorded under (object, pair); the second reads only that entry.

* 607.1  the second refers only to what the FIRST did, not to any other ability (or object).
* 607.3  "the exiled card" when several were exiled: it refers to each of them.
* 607.4  an ability may be in more than one pair.
* 607.5  a pair gained from one effect is linked to each other and to nothing else on the object.
* 607.5a a reference to a choice that was never made is undefined: that part does nothing.
* 400.7  a new object has no links; 607.2p (a choice for a characteristic-defining ability)
         is the stated exception and follows the object across zones.
-/
namespace CR.Linked

/-- which pair of linked abilities of the object: a printed pair, or the pair granted together by
effect `eff` (607.5) -/
inductive Pair where
  | printed (k : Nat)
  | granted (eff k : Nat)
  | castExile
deriving DecidableEq, Repr

/-- one thing the first ability of a pair did: the card exiled, object created, value chosen,
information noted, cost paid -/
structure Rec where
  obj : Nat
  pair : Pair
  val : Nat

abbrev Ledger := List Rec

/-- the first ability of pair p of object o did v -/
def record (L : Ledger) (o : Nat) (p : Pair) (v : Nat) : Ledger := L ++ [⟨o, p, v⟩]

/-- what the second ability of pair p of object o refers to, oldest first -/
def refs (L : Ledger) (o : Nat) (p : Pair) : List Nat :=
  (L.filter (fun r => r.obj == o && r.pair == p)).map (·.val)

/-- 607.2q: the new permanent retains the card identities recorded
for its spell's exile costs. Other links on the spell stay with it. -/
def carryCastExile (ledger : Ledger) (spell permanent : Nat) : Ledger :=
  (refs ledger spell .castExile).foldl (fun current id =>
    record current permanent .castExile id) ledger

/-! ## 607.1 -/

/-- what the first ability did is what the second refers to -/
theorem refs_record (L : Ledger) (o : Nat) (p : Pair) (v : Nat) :
    refs (record L o p v) o p = refs L o p ++ [v] := by
  simp [refs, record, List.filter_append]

theorem carryCastExile_refs (ledger : Ledger) (spell permanent : Nat) :
    refs (carryCastExile ledger spell permanent) permanent .castExile =
      refs ledger permanent .castExile ++ refs ledger spell .castExile := by
  have added (ids : List Nat) (ledger : Ledger) :
      refs (ids.foldl (fun current id => record current permanent .castExile id) ledger)
        permanent .castExile = refs ledger permanent .castExile ++ ids := by
    induction ids generalizing ledger with
    | nil => simp
    | cons id rest ih =>
      rw [List.foldl_cons, ih, refs_record]
      simp [List.append_assoc]
  exact added _ _

/-- "and not by any other ability": another pair of the same object adds nothing -/
theorem other_ability (L : Ledger) (o : Nat) (p q : Pair) (v : Nat) (h : q ≠ p) :
    refs (record L o q v) o p = refs L o p := by
  simp [refs, record, List.filter_append, h]

/-- nor does the same ability of another object (two permanents with the same printed abilities
each see only their own) -/
theorem other_object (L : Ledger) (o o' : Nat) (p q : Pair) (v : Nat) (h : o' ≠ o) :
    refs (record L o' q v) o p = refs L o p := by
  simp [refs, record, List.filter_append, h]

/-- nothing recorded for the pair: it refers to nothing -/
theorem refs_none (L : Ledger) (o : Nat) (p : Pair) (h : ∀ r ∈ L, ¬ (r.obj = o ∧ r.pair = p)) :
    refs L o p = [] := by
  simp only [refs, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.and_eq_true, beq_iff_eq]
  exact h

/-- only things the first ability did are ever referred to -/
theorem refs_sound (L : Ledger) (o : Nat) (p : Pair) (v : Nat) (h : v ∈ refs L o p) :
    ∃ r ∈ L, r.obj = o ∧ r.pair = p ∧ r.val = v := by
  simp only [refs, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, ⟨hr, ho, hp⟩, hv⟩ := h
  exact ⟨r, hr, ho, hp, hv⟩

/-! ## 607.3 several where the text says one -/

/-- the first ability acted twice (e.g. it was copied): the second refers to each result -/
theorem refers_to_each (L : Ledger) (o : Nat) (p : Pair) (a b : Nat) :
    refs (record (record L o p a) o p b) o p = refs L o p ++ [a, b] := by
  simp [refs, record, List.filter_append]

/-! ## 607.4 one ability in two pairs -/

/-- an ability that is the first of two pairs records under both; each second ability reads its own -/
theorem two_pairs (L : Ledger) (o : Nat) (p q : Pair) (v : Nat) (h : p ≠ q) :
    refs (record (record L o p v) o q v) o p = refs L o p ++ [v] ∧
    refs (record (record L o p v) o q v) o q = refs L o q ++ [v] := by
  have h' : q ≠ p := fun e => h e.symm
  simp [refs, record, List.filter_append, h, h']

/-! ## 607.5 a pair gained together -/

/-- the granted pair is linked only within itself: printed pairs do not feed it ... -/
theorem granted_apart (L : Ledger) (o e k j v : Nat) :
    refs (record L o (.printed j) v) o (.granted e k) = refs L o (.granted e k) := by
  simp [refs, record, List.filter_append]

/-- ... it does not feed printed pairs ... -/
theorem printed_apart (L : Ledger) (o e k j v : Nat) :
    refs (record L o (.granted e k) v) o (.printed j) = refs L o (.printed j) := by
  simp [refs, record, List.filter_append]

/-- ... and the same two abilities gained again from another effect are a different pair -/
theorem regranted_apart (L : Ledger) (o e e' k v : Nat) (h : e' ≠ e) :
    refs (record L o (.granted e' k) v) o (.granted e k) = refs L o (.granted e k) := by
  simp [refs, record, List.filter_append, h]

/-! ## 607.2d "the chosen value", 607.5a undefined choices -/

/-- "the (last) chosen value" -/
def chosen (L : Ledger) (o : Nat) (p : Pair) : Option Nat := (refs L o p).getLast?

theorem chosen_last (L : Ledger) (o : Nat) (p : Pair) (v : Nat) :
    chosen (record L o p v) o p = some v := by
  simp [chosen, refs_record]

/-- the part of an ability that uses the chosen value -/
def useChoice {S : Type} (f : Nat → S → S) (c : Option Nat) (s : S) : S :=
  match c with
  | some v => f v s
  | none => s

/-- 607.5a: no choice was made for this pair (the ability was gained without its partner, or the
partner never made a choice): the part that refers to it does nothing -/
theorem undefined_does_nothing {S : Type} (f : Nat → S → S) (L : Ledger) (o : Nat) (p : Pair) (s : S)
    (h : ∀ r ∈ L, ¬ (r.obj = o ∧ r.pair = p)) : useChoice f (chosen L o p) s = s := by
  simp [useChoice, chosen, refs_none L o p h]

/-- a choice made for ANOTHER pair does not define it -/
theorem other_choice_undefined {S : Type} (f : Nat → S → S) (o : Nat) (p q : Pair) (v : Nat) (s : S)
    (h : q ≠ p) : useChoice f (chosen (record [] o q v) o p) s = s := by
  simp [useChoice, chosen, refs, record, h]

/-! ## 607.2a/b "the exiled cards": still in exile -/

/-- the cards the second ability refers to now: recorded by the first AND still in exile -/
def refsIn (inExile : Nat → Bool) (L : Ledger) (o : Nat) (p : Pair) : List Nat :=
  (refs L o p).filter inExile

/-- a card exiled by anything else is not "exiled with" this object, though it is in exile -/
theorem exiled_otherwise (inExile : Nat → Bool) (L : Ledger) (o : Nat) (p : Pair) (c : Nat)
    (h : c ∉ refs L o p) : c ∉ refsIn inExile L o p := by
  simp only [refsIn, List.mem_filter]; exact fun hc => h hc.1

/-- a card that has left exile is no longer referred to (it is a new object elsewhere, 400.7) -/
theorem left_exile (inExile : Nat → Bool) (L : Ledger) (o : Nat) (p : Pair) (c : Nat)
    (h : inExile c = false) : c ∉ refsIn inExile L o p := by
  simp [refsIn, h]

/-! ## 400.7 a new object has no links; 607.2p the exception -/

/-- an object that changed zones is a new object (new id n): nothing is linked to it -/
theorem new_object_no_links (L : Ledger) (n : Nat) (p : Pair) (h : ∀ r ∈ L, r.obj ≠ n) :
    refs L n p = [] :=
  refs_none L n p (fun r hr hc => h r hr hc.1)

/-- 607.2p: the choice made for a characteristic-defining ability goes with the object: the
records of pair p of old object o, repeated for the new object n -/
def carry (L : Ledger) (o n : Nat) (p : Pair) : Ledger :=
  L ++ (L.filter (fun r => r.obj == o && r.pair == p)).map (fun r => { r with obj := n })

theorem carry_keeps_choice (L : Ledger) (o n : Nat) (p : Pair) (h : ∀ r ∈ L, r.obj ≠ n) :
    refs (carry L o n p) n p = refs L o p := by
  have h0 := new_object_no_links L n p h
  simp only [refs, carry, List.filter_append, List.map_append] at h0 ⊢
  rw [h0, List.nil_append, List.filter_map, List.map_map]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  simp only [Function.comp, beq_self_eq_true, Bool.true_and]
  cases hp : (r.pair == p) <;> simp

/-- only that pair is carried: every other link of the old object is gone for the new one -/
theorem carry_only_that_pair (L : Ledger) (o n : Nat) (p q : Pair) (h : ∀ r ∈ L, r.obj ≠ n)
    (hq : q ≠ p) : refs (carry L o n p) n q = [] := by
  apply refs_none
  intro r hr hc
  simp only [carry, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hr
  cases hr with
  | inl hr => exact h r hr hc.1
  | inr hr =>
    obtain ⟨r', ⟨_, _, hp'⟩, e⟩ := hr
    rw [← e] at hc
    exact hq (hc.2.symm.trans hp')

end CR.Linked

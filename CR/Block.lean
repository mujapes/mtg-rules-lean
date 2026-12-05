import CR.Declare
/-!
# CR 509.1 — declaring blockers, on the generic declaration (Declare.lean)

* 509.1a defending player's untapped non-battle creatures; each blocks one attacker
         (unless an effect lets it block more: that is a relaxed restriction)
* 509.1b restrictions; 509.1c maximum requirements obeyed
A choice = (blocker, attacker) pair. "One attacker each" is part of the restriction.
-/
namespace CR.Blk
open CR.Decl

structure BC where
  id : Nat
  ctrl : Nat
  tapped : Bool
  battle : Bool
  multi : Bool      -- may block any number / additional creatures (509.1a exception)
deriving DecidableEq, Repr

def canBlock (dp : Nat) (b : BC) : Bool := b.ctrl == dp && !b.tapped && !b.battle

/-- 509.1a: a blocker without `multi` appears in at most one pair. -/
def oneEach (D : List (BC × Nat)) : Bool :=
  D.all fun p => p.1.multi || (D.filter (·.1 == p.1)).length ≤ 1

def eligible (dp : Nat) (bs : List BC) (atk : List Nat) : List (BC × Nat) :=
  (bs.filter (canBlock dp)).flatMap fun b => atk.map (b, ·)

def rules (extra : List (BC × Nat) → Bool) (reqs : List (List (BC × Nat) → Bool)) :
    Rules (BC × Nat) := { restrict := fun D => oneEach D && extra D, reqs := reqs }

/-- Every pair in a legal block uses an eligible blocker and a real attacker (509.1a). -/
theorem legal_eligible (dp : Nat) (bs : List BC) (atk : List Nat) extra reqs D
    (h : CR.Decl.legal (rules extra reqs) (eligible dp bs atk) D = true) :
    ∀ p ∈ D, canBlock dp p.1 = true ∧ p.1 ∈ bs ∧ p.2 ∈ atk := by
  intro p hp
  have := legal_sub _ _ D h p hp
  simp only [eligible, List.mem_flatMap, List.mem_map, List.mem_filter] at this
  obtain ⟨b, ⟨hb, hc⟩, a, ha, rfl⟩ := this
  exact ⟨hc, hb, ha⟩

/-- 509.1a: in a legal block, a creature without `multi` blocks at most one attacker. -/
theorem legal_one_each (dp : Nat) (bs : List BC) (atk : List Nat) extra reqs D
    (h : CR.Decl.legal (rules extra reqs) (eligible dp bs atk) D = true) (p : BC × Nat) (hp : p ∈ D)
    (hm : p.1.multi = false) : (D.filter (·.1 == p.1)).length ≤ 1 := by
  simp only [CR.Decl.legal, rules, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1.2.1 p hp
  simp [hm] at this; exact this

/-- No blocks is always a candidate obeying 509.1a, so if the extra restrictions allow
it, a legal block declaration always exists. -/
theorem legal_exists (dp : Nat) (bs : List BC) (atk : List Nat) extra reqs (h0 : extra [] = true) :
    ∃ D, CR.Decl.legal (rules extra reqs) (eligible dp bs atk) D = true := by
  have hn : ∀ l : List (BC × Nat), [] ∈ subs l := by
    intro l; induction l with
    | nil => simp [subs]
    | cons x xs ih => simp only [subs, List.mem_append]; exact Or.inl ih
  exact CR.Decl.legal_exists (rules extra reqs) _ [] (hn _) (by simp [rules, oneEach, h0])

end CR.Blk

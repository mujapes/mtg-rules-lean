import CR.Commander
/-!
# 702.124 partner abilities (R32): two commanders — general rules over card data

The partner family modifies Commander deck construction (903) before the game begins (702.124a).
Card data: `CD` (name, legendary, creature, legendary Background enchantment, legendary Time Lord
Doctor creature with no other creature types, colour identity bits, its partner abilities).
A commander choice is a list of cards and, for two, the partner ability each one uses.

* 702.124a/g/h-m: `pairOK`: the pair is allowed through ONE ability of each (the chosen ones);
  `cmdOK`: one legendary commander, or two through partner abilities; never more than two
  (cmd_le_two, 702.124g)
* 702.124f: different partner abilities can't be combined (mixed_fails)
* 702.124h partner, 124i partner—[text] (same text), 124j partner with [name] (each names the other),
  124k choose a Background (the other is a legendary Background; a Background is never a commander
  on its own: background_alone_fails), 124m Doctor's companion (the other a Time Lord Doctor)
* 702.124b: the deck is exactly 100 cards including both commanders (deckOK)
* 702.124c: the commander's colour identity is the union of both (ident_pair)
* 702.124d: commander tax counts each commander's own casts (tax_independent, Cmd.tax)
* 702.124n: "partner" by name means only that ability (isPartnerFamily: the five named kinds,
  not other variants `other`)
-/
namespace CR.KwPartner
open CR

inductive PAb where
  | partner
  | partnerText (t : Nat)     -- partner—[text], text code
  | partnerWith (nm : Nat)    -- partner with [name]
  | chooseBg                  -- choose a Background
  | docCompanion              -- Doctor's companion
  | other (k : Nat)           -- any other partner variant (702.124n)
deriving DecidableEq

structure CD where
  name : Nat
  legendary : Bool
  creature : Bool
  background : Bool := false   -- legendary Background enchantment card
  timeLordDoctor : Bool := false   -- legendary Time Lord Doctor creature card with no other creature types
  ident : Nat := 0              -- colour identity bits (903.4)
  pabs : List PAb := []

/-- 702.124n: the abilities an unnamed reference to "partner" covers -/
def isPartnerFamily : PAb → Bool
  | .partner | .partnerText _ | .partnerWith _ => true
  | _ => false

/-- 702.124h-m: two cards may be commanders together through abilities pa (of a) and pb (of b) -/
def pairBy (a b : CD) (pa pb : Option PAb) : Bool :=
  match pa, pb with
  | some .partner, some .partner => a.legendary && b.legendary                          -- 124h
  | some (.partnerText t), some (.partnerText u) => a.legendary && b.legendary && t == u   -- 124i
  | some (.partnerWith n), some (.partnerWith m) => a.legendary && b.legendary && n == b.name && m == a.name   -- 124j
  | some .chooseBg, none => b.background && b.legendary                                -- 124k
  | none, some .chooseBg => a.background && a.legendary
  | some .docCompanion, none => a.legendary && a.creature && b.timeLordDoctor && b.legendary && b.creature   -- 124m
  | none, some .docCompanion => b.legendary && b.creature && a.timeLordDoctor && a.legendary && a.creature
  | _, _ => false

/-- the ability used must be one the card has (702.124g: one of its partner abilities, chosen) -/
def has (c : CD) : Option PAb → Bool
  | none => true
  | some p => c.pabs.contains p

def pairOK (a b : CD) (pa pb : Option PAb) : Bool := has a pa && has b pb && pairBy a b pa pb

/-- 903.3 / 702.124a: the commander designation: one legendary (non-Background, 702.124k) card, or two by pairOK -/
def cmdOK : List CD → Option PAb → Option PAb → Bool
  | [a], _, _ => a.legendary && !a.background
  | [a, b], pa, pb => pairOK a b pa pb
  | _, _, _ => false

/-- 702.124b: 100 cards including the commanders -/
def deckOK (deck cmds : List CD) : Bool := deck.length + cmds.length == 100

/-- 702.124c: combined colour identity -/
def identOf (cmds : List CD) : Nat := cmds.foldl (fun acc c => acc ||| c.ident) 0

/-! ## Theorems (all cards) -/

/-- THEOREM (702.124g): never more than two commanders -/
theorem cmd_le_two (cs : List CD) (pa pb) (h : cmdOK cs pa pb = true) : cs.length ≤ 2 := by
  match cs with
  | [] => simp [cmdOK] at h
  | [_] => simp
  | [_, _] => simp
  | _ :: _ :: _ :: _ => simp [cmdOK] at h

/-- THEOREM (702.124f): partner and partner with [name] can't be combined (nor any two different kinds) -/
theorem mixed_fails (a b : CD) (n : Nat) : pairBy a b (some .partner) (some (.partnerWith n)) = false ∧
    pairBy a b (some (.partnerWith n)) (some .partner) = false ∧
    pairBy a b (some .partner) (some .chooseBg) = false := ⟨rfl, rfl, rfl⟩

/-- THEOREM (702.124h): two legendary cards with partner -/
theorem partner_pair (a b : CD) (ha : a.pabs.contains .partner = true) (hb : b.pabs.contains .partner = true)
    (la : a.legendary = true) (lb : b.legendary = true) : cmdOK [a, b] (some .partner) (some .partner) = true := by
  simp [cmdOK, pairOK, has, pairBy, la, lb, List.contains_iff_mem.mp ha, List.contains_iff_mem.mp hb]

/-- THEOREM (702.124i): partner—[text] needs the SAME text -/
theorem text_differs (a b : CD) (t u : Nat) (h : t ≠ u) : pairBy a b (some (.partnerText t)) (some (.partnerText u)) = false := by
  simp [pairBy, h]

/-- THEOREM (702.124j): partner with [name] needs each to name the other -/
theorem with_names (a b : CD) (n m : Nat) (h : pairBy a b (some (.partnerWith n)) (some (.partnerWith m)) = true) :
    n = b.name ∧ m = a.name := by
  simp only [pairBy, Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.2, h.2⟩

/-- THEOREM (702.124k): choose a Background pairs only with a legendary Background, which is never a commander alone -/
theorem bg_needs_background (a b : CD) (h : pairBy a b (some .chooseBg) none = true) : b.background = true :=
  by simp only [pairBy, Bool.and_eq_true] at h; exact h.1

theorem background_alone_fails (a : CD) (h : a.background = true) (pa pb) : cmdOK [a] pa pb = false := by
  simp [cmdOK, h]

/-- THEOREM (702.124m): Doctor's companion pairs only with a Time Lord Doctor -/
theorem doc_needs_doctor (a b : CD) (h : pairBy a b (some .docCompanion) none = true) : b.timeLordDoctor = true := by
  simp only [pairBy, Bool.and_eq_true] at h; exact h.1.1.2

/-- THEOREM (702.124g): an ability the card doesn't have can't be used -/
theorem must_have (a b : CD) (pa : PAb) (pb) (h : a.pabs.contains pa = false) : pairOK a b (some pa) pb = false := by
  have h' : pa ∉ a.pabs := fun m => by simp at h; exact h m
  simp [pairOK, has, h']

/-- THEOREM (702.124b): with two commanders, 98 other cards -/
theorem deck_98 (deck : List CD) (a b : CD) (h : deckOK deck [a, b] = true) : deck.length = 98 := by
  simp only [deckOK, beq_iff_eq, List.length_cons, List.length_nil] at h; omega

/-- THEOREM (702.124c): the commander's colour identity is both identities combined -/
theorem ident_pair (a b : CD) : identOf [a, b] = a.ident ||| b.ident := by
  simp [identOf, Nat.zero_or]

/-- THEOREM (702.124d/903.8): each commander's tax counts only its own casts -/
theorem tax_independent (casts1 casts2 : Nat) : Cmd.tax casts1 = 2 * casts1 ∧ Cmd.tax casts2 = 2 * casts2 := ⟨rfl, rfl⟩

/-- THEOREM (702.124n): "partner" by name covers exactly partner, partner—[text], partner with [name] -/
theorem family (p : PAb) : isPartnerFamily p = true ↔ (p = .partner ∨ (∃ t, p = .partnerText t) ∨ ∃ n, p = .partnerWith n) := by
  cases p <;> simp [isPartnerFamily]

end CR.KwPartner

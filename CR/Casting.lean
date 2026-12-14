/-!
# CR 601-602, 106, 117.1a, 307.1 — Casting: timing, cost, payment

* 117.1a/307.1  a sorcery-speed spell (sorcery, creature, artifact, ... without flash)
          can be cast only during its controller's main phase, when the stack is empty;
          instants (and flash) any time the player has priority
* 601.2f  total cost = mana cost + additional costs + increases - reductions (generic
          reductions can't take the generic part below zero, 601.2f)
* 601.2h  the player pays the total cost; colored requirements need that color,
          generic can be paid with any mana (106.1, 107.4)
* 727/601.2 (illegal action) if a cost can't be paid the whole cast is reversed: the
          game returns to the moment before it began
-/

namespace CR

structure Mana where
  w : Nat := 0
  u : Nat := 0
  b : Nat := 0
  r : Nat := 0
  g : Nat := 0
  c : Nat := 0
deriving DecidableEq, Repr

def Mana.add (a b : Mana) : Mana :=
  { w := a.w + b.w, u := a.u + b.u, b := a.b + b.b, r := a.r + b.r, g := a.g + b.g, c := a.c + b.c }

def Mana.total (m : Mana) : Nat := m.w + m.u + m.b + m.r + m.g + m.c

structure Cost where
  colored : Mana          -- specific symbols ({C} counts as colorless-specific)
  generic : Nat
  snowS : Nat := 0       -- 107.4h (R24): {S} symbols: paid with mana from snow sources (GameCast.payS); generic reductions do not touch it (totalCost)
  phy : Mana := {}   -- 107.4f/702.150a (R42, GAPS 338 (4)): Phyrexian symbols by colour: each paid with one mana of its colour or 2 life (CR/KwCompleatedLoop.payPhy)

/-- 601.2f: increases add generic, reductions remove generic but not below zero -/
def totalCost (base : Cost) (incr reduce : Nat) : Cost :=
  { base with generic := base.generic + incr - reduce }

/-- pay `n` generic from amounts in order, each as far as it goes -/
def spend : Nat → List Nat → List Nat
  | _, [] => []
  | n, x :: xs => (x - min n x) :: spend (n - min n x) xs

def ofList : List Nat → Mana
  | [c, w, u, b, r, g] => { w, u, b, r, g, c }
  | _ => {}

theorem spend_sum : ∀ (xs : List Nat) (n : Nat), n ≤ xs.sum → (spend n xs).sum + n = xs.sum
  | [], n, h => by simp at h; simp [spend, h]
  | x :: xs, n, h => by
    simp only [spend, List.sum_cons] at *
    have := spend_sum xs (n - min n x) (by omega)
    omega

theorem spend_len : ∀ (xs : List Nat) (n : Nat), (spend n xs).length = xs.length
  | [], _ => rfl
  | _ :: xs, n => by simp [spend, spend_len xs]

/-- 107.4f: the mana part after choosing lf symbols paid with life (the rest become coloured symbols) -/
def Gm.phyMana (k : Cost) (lf : Mana) : Cost :=
  { k with colored := ⟨k.colored.w + (k.phy.w - lf.w), k.colored.u + (k.phy.u - lf.u), k.colored.b + (k.phy.b - lf.b),
      k.colored.r + (k.phy.r - lf.r), k.colored.g + (k.phy.g - lf.g), k.colored.c + (k.phy.c - lf.c)⟩, phy := {} }
/-- 107.4f: without a choice to pay life, each Phyrexian symbol costs
one mana of its color. Costs whose choices are already resolved are unchanged. -/
def Cost.allMana (k : Cost) : Cost :=
  if k.phy = {} then k else Gm.phyMana k {}

@[simp] theorem Cost.allMana_plain (k : Cost) (h : k.phy = {}) : k.allMana = k := by
  simp [Cost.allMana, h]

@[simp] theorem Cost.allMana_snow (k : Cost) : k.allMana.snowS = k.snowS := by
  unfold Cost.allMana
  split <;> rfl

theorem Cost.allMana_colored_total (k : Cost) :
    k.allMana.colored.total = k.colored.total + k.phy.total := by
  by_cases h : k.phy = {}
  · simp [Cost.allMana, Gm.phyMana, h, Mana.total]
  · simp [Cost.allMana, Gm.phyMana, h, Mana.total]
    omega

/-- 601.2h: pay colored symbols exactly, then generic from whatever is left
(here in a fixed order c, w, u, b, r, g; which mana pays generic is the player's
choice in the rules and does not change whether payment is possible). -/
def pay (pool : Mana) (k : Cost) : Option Mana :=
  if k.colored.w ≤ pool.w ∧ k.colored.u ≤ pool.u ∧ k.colored.b ≤ pool.b ∧ k.colored.r ≤ pool.r ∧
     k.colored.g ≤ pool.g ∧ k.colored.c ≤ pool.c then
    let p : Mana := { w := pool.w - k.colored.w, u := pool.u - k.colored.u, b := pool.b - k.colored.b,
                      r := pool.r - k.colored.r, g := pool.g - k.colored.g, c := pool.c - k.colored.c }
    if k.generic + k.snowS ≤ p.total then some (ofList (spend (k.generic + k.snowS) [p.c, p.w, p.u, p.b, p.r, p.g]))
    else none
  else none

/-- 117.1a/307.1 timing -/
def mayCast (sorcerySpeed mainPhase ownTurn stackEmpty : Bool) : Bool :=
  !sorcerySpeed || (mainPhase && ownTurn && stackEmpty)

/-! ## Theorems -/

/-- 601.2h: paying spends exactly the total cost — no mana created or lost -/
theorem pay_conserves (pool : Mana) (k : Cost) (p' : Mana) (h : pay pool k = some p') :
    p'.total + k.colored.total + (k.generic + k.snowS) = pool.total := by
  unfold pay at h
  split at h
  · next hc =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    dsimp only at h
    split at h
    · next hg =>
      simp only [Option.some.injEq] at h; subst h
      have hs := spend_sum [pool.c - k.colored.c, pool.w - k.colored.w, pool.u - k.colored.u, pool.b - k.colored.b, pool.r - k.colored.r, pool.g - k.colored.g] (k.generic + k.snowS) (by simp [Mana.total] at hg; simp; omega)
      generalize hl : spend (k.generic + k.snowS) _ = l at hs
      have hlen := spend_len [pool.c - k.colored.c, pool.w - k.colored.w, pool.u - k.colored.u, pool.b - k.colored.b, pool.r - k.colored.r, pool.g - k.colored.g] (k.generic + k.snowS)
      rw [hl] at hlen
      match l, hlen with
      | [c, w, u, b, r, g], _ => simp [ofList, Mana.total] at hs ⊢; omega
    · cases h
  · cases h

/-- 601.2h: payment succeeds exactly when every colored requirement is covered and
enough mana remains for the generic part -/
theorem pay_iff (pool : Mana) (k : Cost) :
    (pay pool k).isSome = true ↔
      (k.colored.w ≤ pool.w ∧ k.colored.u ≤ pool.u ∧ k.colored.b ≤ pool.b ∧ k.colored.r ≤ pool.r ∧
       k.colored.g ≤ pool.g ∧ k.colored.c ≤ pool.c) ∧ k.colored.total + (k.generic + k.snowS) ≤ pool.total := by
  unfold pay
  constructor
  · intro h
    split at h
    · next hc =>
      dsimp only at h
      split at h
      · next hg => refine ⟨hc, ?_⟩; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc; simp only [Mana.total] at *; omega
      · simp at h
    · simp at h
  · rintro ⟨hc, ht⟩
    rw [if_pos hc]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    dsimp only
    rw [if_pos (by simp only [Mana.total] at *; omega)]
    rfl

/-- A mana-only payment must cover every Phyrexian symbol before it can
cover the rest of the cost. -/
theorem pay_allMana_phy_short (pool : Mana) (k : Cost) (h : pool.total < k.phy.total) :
    pay pool k.allMana = none := by
  cases hp : pay pool k.allMana with
  | none => rfl
  | some left =>
    have paid := pay_conserves _ _ _ hp
    rw [Cost.allMana_colored_total] at paid
    omega

/-- 601.2f: reductions never push the generic cost below zero (Nat), and reducing never
raises the cost -/
theorem reduce_le (base : Cost) (i r : Nat) : (totalCost base i r).generic ≤ base.generic + i := by
  simp [totalCost]

/-- 307.1: a sorcery-speed spell can't be cast while anything is on the stack -/
theorem sorcery_needs_empty_stack (m o : Bool) : mayCast true m o false = false := by
  simp [mayCast]

/-- 117.1a: instants (no sorcery-speed restriction) can always be cast with priority -/
theorem instant_any_time (m o e : Bool) : mayCast false m o e = true := by
  simp [mayCast]

/-- 727: an attempt whose cost can't be paid changes nothing -/
def tryCast {σ : Type} (s : σ) (pool : Mana) (k : Cost) (commit : σ → Mana → σ) : σ :=
  match pay pool k with
  | some p => commit s p
  | none => s

theorem failed_cast_reverts {σ : Type} (s : σ) (pool : Mana) (k : Cost) (commit : σ → Mana → σ)
    (h : pay pool k = none) : tryCast s pool k commit = s := by
  simp [tryCast, h]

end CR

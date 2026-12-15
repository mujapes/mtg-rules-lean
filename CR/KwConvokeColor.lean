import CR.ReduceSym
import CR.KwConvokeLoop
/-!
# 702.51a convoke: each creature pays {1} OR one mana of its colour (R82, GAPS 360, ledger F109)

702.51a and the ruling ~/mtg/rules/extra/rulings_text.txt:13479 ("Tapping a creature ... will still pay
for only {1} or one mana of that creature's color"). CR/KwConvokeLoop.cvRed is generic only (Rules.cred
is a Nat); this leaf is the per-creature payment model with colour:
* a creature's payment choice `Option Nat`: none = {1}, some t = one mana of type t (ReduceSym.one:
  1 w, 2 u, 3 b, 4 r, 5 g); legal only if bit t-1 of the creature's colour (105.1 Col bits) is set
* the payments reduce the cost one after another by 118.7 (Cost.redBy)
Theorems: one mana per creature, never colourless, never a colour the creature lacks; the total paid
never exceeds the number of creatures nor the cost, and equals the number of creatures when the
generic part is large enough; all-{1} choices are exactly the loop's generic reduction.
-/
namespace CR.KwConvokeColor
open CR CR.CostReduce CR.ReduceSym

/-- 702.51a: none = pay {1}; some t = pay one mana of colour t -/
def legal (col : Nat) : Option Nat → Bool
  | none => true
  | some t => 1 ≤ t && t ≤ 5 && col.testBit (t - 1)

def amt : Option Nat → Cost
  | none => { colored := {}, generic := 1 }
  | some t => { colored := one t, generic := 0 }

/-- the cost after the convoking creatures' payments, in order -/
def payAll (k : Cost) : List (Option Nat) → Cost
  | [] => k
  | p :: ps => payAll (k.redBy (amt p)) ps

def tot (k : Cost) : Nat := k.colored.total + k.generic

/-- per-type count of a mana amount: 0 c, 1 w, 2 u, 3 b, 4 r, 5 g -/
def cnt (m : Mana) : Nat → Nat
  | 0 => m.c | 1 => m.w | 2 => m.u | 3 => m.b | 4 => m.r | _ => m.g

/-- THEOREM (702.51a): each creature pays exactly one mana -/
theorem one_mana (p : Option Nat) : tot (amt p) = 1 := by
  cases p with
  | none => rfl
  | some t =>
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => rfl

/-- THEOREM (702.51a): a legal coloured payment is one mana of a colour the creature has,
never colourless, never another colour -/
theorem own_colour (col : Nat) (p : Option Nat) (hl : legal col p = true) (i : Nat) (hi : i ≤ 5)
    (hn : cnt (amt p).colored i ≠ 0) : 1 ≤ i ∧ col.testBit (i - 1) = true := by
  cases p with
  | none => simp [amt, cnt] at hn; split at hn <;> simp_all
  | some t =>
    simp [legal] at hl
    obtain ⟨⟨h1, h5⟩, hb⟩ := hl
    have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [amt, one, cnt]

/-- THEOREM (702.51a): a colourless creature can only pay {1} -/
theorem colourless_generic (p : Option Nat) (hl : legal 0 p = true) : p = none := by
  cases p with
  | none => rfl
  | some t => simp [legal] at hl

theorem one_sum (t : Nat) : (one t).w + (one t).u + (one t).b + (one t).r + (one t).g + (one t).c = 1 := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => rfl

theorem one_cases (t : Nat) : one t = { c := 1 } ∨ one t = { w := 1 } ∨ one t = { u := 1 } ∨ one t = { b := 1 } ∨ one t = { r := 1 } ∨ one t = { g := 1 } := by
  match t with
  | 0 => simp [one] | 1 => simp [one] | 2 => simp [one] | 3 => simp [one] | 4 => simp [one] | 5 => simp [one]
  | _ + 6 => simp [one]

/-- one payment lowers the total by at most one -/
theorem step_le (k : Cost) (p : Option Nat) : tot k ≤ tot (k.redBy (amt p)) + 1 := by
  cases p with
  | none => simp [tot, Cost.redBy, Mana.add, amt, sub6, over6, Mana.total]; omega
  | some t =>
    rcases one_cases t with h | h | h | h | h | h <;>
      simp [amt, h, tot, Cost.redBy, Mana.add, sub6, over6, Mana.total] <;> omega

/-- with generic left, one payment lowers the total by exactly one and generic by at most one -/
theorem step_eq (k : Cost) (p : Option Nat) (hg : 1 ≤ k.generic) :
    tot (k.redBy (amt p)) + 1 = tot k ∧ k.generic ≤ (k.redBy (amt p)).generic + 1 := by
  cases p with
  | none => simp [tot, Cost.redBy, Mana.add, amt, sub6, over6, Mana.total]; omega
  | some t =>
    rcases one_cases t with h | h | h | h | h | h <;>
      simp [amt, h, tot, Cost.redBy, Mana.add, sub6, over6, Mana.total] <;> omega

/-- THEOREM (601.2f/702.51a): the convoking creatures pay at most one mana each and never more
than the cost -/
theorem paid_le (k : Cost) (ps : List (Option Nat)) :
    tot k ≤ tot (payAll k ps) + ps.length ∧ tot (payAll k ps) ≤ tot k := by
  induction ps generalizing k with
  | nil => simp [payAll]
  | cons p ps ih =>
    have h1 := step_le k p
    have h2 := CostReduce.red_total_le k (amt p)
    have := ih (k.redBy (amt p))
    simp only [payAll, List.length_cons, tot] at *; omega

/-- THEOREM (702.51a): with enough generic, the total paid is exactly the number of creatures -/
theorem paid_eq (k : Cost) (ps : List (Option Nat)) (hg : ps.length ≤ k.generic) :
    tot (payAll k ps) + ps.length = tot k := by
  induction ps generalizing k with
  | nil => simp [payAll]
  | cons p ps ih =>
    have h := step_eq k p (by simp at hg; omega)
    have := ih (k.redBy (amt p)) (by simp at hg; omega)
    simp only [payAll, List.length_cons] at *; omega

/-- THEOREM: all {1} payments are the loop's generic-only reduction (KwConvokeLoop.cvRed / redC) -/
theorem all_generic (k : Cost) (n : Nat) :
    payAll k (List.replicate n none) = { k with generic := k.generic - n } := by
  induction n generalizing k with
  | zero => simp [payAll]
  | succ n ih =>
    simp only [List.replicate_succ, payAll, ih]
    simp [Cost.redBy, Mana.add, amt, sub6, over6]; omega

/-- THEOREM (702.51a, the ruling case): a red creature pays the {R} of a cost {R} that {1}-only
convoke cannot reduce -/
theorem red_pays_red : payAll { colored := { r := 1 }, generic := 0 } [some 4] = { colored := {}, generic := 0 } ∧
    legal 8 (some 4) = true ∧ payAll { colored := { r := 1 }, generic := 0 } [none] = { colored := { r := 1 }, generic := 0 } := by
  refine ⟨rfl, by decide, rfl⟩


/-! ## R83 (GAPS 361): the colour payment on the loop's castC

`Rules.credC` (hub, R83) is a coloured 601.2f reduction (a Cost) applied by 118.7 (`Cost.redBy`,
`GameValidAll.redCC`) before the generic `Rules.cred`; none face down (`credCF`). The caster's
choice per convoking creature is an input `pc g id` (none = {1}, some t = one mana of type t); an
illegal colour choice falls back to {1}. With `convokeR`, cred counts the {1} payers and credC the
coloured ones. -/
open CR.KwConvokeLoop CR.GameValidAll CR.GameValid CR.Gm

/-- the payment of chosen creature i: only an untapped creature the caster controls (702.51a) -/
def payOf (pc : Game → Nat → Option Nat) (g : Game) (pl i : Nat) : Option (Option Nat) :=
  match g.objs.find? (fun o => o.p.id == i && canConvoke pl o) with
  | some o => some (if legal (colNow g o.p) (pc g i) then pc g i else none)
  | none => none

def pays (pc : Game → Nat → Option Nat) (g : Game) (pl : Nat) : List (Option Nat) :=
  (KwConvokeLoop.chosen g).filterMap (payOf pc g pl)

def cntP (l : List (Option Nat)) (t : Nat) : Nat := l.count (some t)

/-- the coloured reduction (Rules.credC) -/
def cvC (cv : Nat → Bool) (pc : Game → Nat → Option Nat) (g : Game) (pl nm : Nat) : Cost :=
  if cv nm then
    let l := pays pc g pl
    { colored := { w := cntP l 1, u := cntP l 2, b := cntP l 3, r := cntP l 4, g := cntP l 5 }, generic := 0 }
  else { colored := {}, generic := 0 }

/-- the generic reduction (Rules.cred): the {1} payers -/
def cvG (cv : Nat → Bool) (pc : Game → Nat → Option Nat) (g : Game) (pl nm : Nat) : Nat :=
  if cv nm then (pays pc g pl).count none else 0

def convokeR (cv : Nat → Bool) (pc : Game → Nat → Option Nat) (R : Rules) : Rules :=
  { R with xcast := convokeX cv, cred := cvG cv pc, credC := cvC cv pc }

/-- 702.51d: registering convoke twice leaves one payment choice and
one reduction in the actual casting rules. -/
theorem convoke_redundant (cv : Nat → Bool) (pc : Game → Nat → Option Nat) (R : Rules) :
    convokeR cv pc (convokeR cv pc R) = convokeR cv pc R := rfl

/-- the loop's castC reads exactly this coloured reduction (not face down) -/
theorem loop_credC (cv pc R g pl nm) : credCF (convokeR cv pc R) false g pl nm = cvC cv pc g pl nm := rfl

/-- 708.4: face down, no coloured reduction -/
theorem loop_credC_fd (cv pc R g pl nm) : credCF (convokeR cv pc R) true g pl nm = { colored := {}, generic := 0 } := rfl

/-- 702.51a: a red creature (colour bit 3) the caster can convoke with, paying {R}, pays {R} -/
theorem payOf_red (pc : Game → Nat → Option Nat) (g : Game) (pl i : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == i && canConvoke pl o) = some o)
    (hr : (colNow g o.p).testBit 3 = true) (hp : pc g i = some 4) : payOf pc g pl i = some (some 4) := by
  simp [payOf, hf, legal, hr, hp]

/-- THEOREM (702.51a, ruling 13479, on the loop): one red creature tapped for convoke paying {R}
pays {R} of the cast cost: the cost's {R} drops by one, nothing else changes -/
theorem loop_pays_red (cv : Nat → Bool) (pc : Game → Nat → Option Nat) (g : Game) (pl nm : Nat)
    (cost : Nat → Cost) (hc : cv nm = true) (hp : pays pc g pl = [some 4]) (hr : 1 ≤ (cost nm).colored.r) :
    (redCC (cvC cv pc g pl nm) nm cost nm).colored = { (cost nm).colored with r := (cost nm).colored.r - 1 } ∧
    (redCC (cvC cv pc g pl nm) nm cost nm).generic = (cost nm).generic := by
  simp [redCC, cvC, hc, hp, cntP, Cost.redBy, Mana.add, sub6, over6]
  omega

theorem count_six (l : List (Option Nat)) :
    l.count none + cntP l 1 + cntP l 2 + cntP l 3 + cntP l 4 + cntP l 5 ≤ l.length := by
  induction l with
  | nil => simp [cntP]
  | cons a l ih =>
    simp only [cntP] at ih ⊢
    rcases a with _ | _ | _ | _ | _ | _ | _ | t <;> simp [List.count_cons] <;> omega

/-- THEOREM (702.51a): generic plus coloured reduction never exceeds the creatures tapped -/
theorem loop_total_le (cv : Nat → Bool) (pc : Game → Nat → Option Nat) (g : Game) (pl nm : Nat) :
    cvG cv pc g pl nm + tot (cvC cv pc g pl nm) ≤ (KwConvokeLoop.chosen g).length := by
  have h1 := count_six (pays pc g pl)
  have h2 : (pays pc g pl).length ≤ (KwConvokeLoop.chosen g).length := List.length_filterMap_le _ _
  unfold cvG cvC tot; split
  · simp [Mana.total]; omega
  · simp [Mana.total]

/-- THEOREM: default card data (no coloured reduction): the cast cost is the old one -/
theorem default_old (R : Rules) (h : R.credC = fun _ _ _ => { colored := {}, generic := 0 })
    (fd : Bool) (g : Game) (pl nm : Nat) : redCC (credCF R fd g pl nm) nm R.cost = R.cost := by
  unfold credCF; split <;> simp [h]

end CR.KwConvokeColor

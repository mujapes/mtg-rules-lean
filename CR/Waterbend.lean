import CR.PaySub
/-!
# 701.67 waterbend: a labelled payment substitute (GAPS 133)

701.67a "Waterbend [cost]": for each GENERIC mana in that cost you may tap an untapped artifact or
creature you control instead of paying it. 701.67b: when the waterbend cost is only part of the
total cost (601.2f totals it with everything else), the taps may pay only the generic mana that
came from the waterbend part. So the total cost keeps a label: `wgen` = the generic amount of the
waterbend component. The taps (`wb`, object ids) are generic-only substitutions run through the
one substitute rule (PaySub.subAll, shared with convoke/improvise/delve: every object once,
nothing paid that is not left in the cost), capped by `wgen`.
701.67c: "whenever a player waterbends" = whenever they pay a waterbend cost, however paid.
-/
namespace CR.Waterbend
open CR

/-- the total cost with its waterbend component labelled (601.2f keeps the label) -/
structure WCost where
  total : Cost
  wgen  : Nat   -- generic mana that came from the waterbend cost
  hle   : wgen ≤ total.generic

/-- 701.67a/b: pay `t.total` using other substitutes `use` and waterbend taps `wb`
(`ok` = the tapped object is an untapped artifact or creature the payer controls) -/
def pay (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) : Option Cost :=
  if wb.length ≤ t.wgen && wb.all ok then subAll t.total (use ++ wb.map fun i => (i, none)) else none

/-- 701.67b: waterbend pays at most the waterbend cost's generic part, even when the total has
more generic mana -/
theorem pay_cap (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) : wb.length ≤ t.wgen := by
  unfold pay at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
  · cases h

/-- 701.67a: every tapped object is an allowed one -/
theorem pay_ok (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) : ∀ i ∈ wb, ok i = true := by
  unfold pay at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc; exact hc.2
  · cases h

/-- 701.67a + 601.2h: no object both convokes/improvises and waterbends, none taps twice -/
theorem pay_distinct (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) :
    ((use ++ wb.map fun i => ((i, none) : Nat × Option Nat)).map (·.1)).Nodup := by
  unfold pay at h; split at h
  · exact subAll_distinct _ _ _ h
  · cases h

/-- each tap pays exactly one mana: the cost left shrinks by one per substitution -/
theorem pay_size (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) :
    c.size + use.length + wb.length = t.total.size := by
  unfold pay at h; split at h
  · have := subAll_size _ _ _ h; simp at this; omega
  · cases h

/-- the waterbend component alone (701.67a): the label is the whole generic part -/
def alone (c : Cost) : WCost := ⟨c, c.generic, Nat.le_refl _⟩

/-- 701.67c: a waterbend trigger fires on paying the cost, whatever mix of mana and taps paid it -/
def waterbends (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) : Bool := (pay t ok use wb).isSome

theorem waterbends_any_mix (t : WCost) (ok : Nat → Bool) (use : List (Nat × Option Nat)) (wb : List Nat) (c : Cost) (h : pay t ok use wb = some c) :
    waterbends t ok use wb = true := by simp [waterbends, h]

end CR.Waterbend

import CR.Depend
/-!
# The general layer pass (613.1-613.3, 613.8a-c, 613.10, 613.11)

One pass over a store of continuous effects, for every characteristic type `χ`, player-state type
`π` and rule-state type `ρ` (all parameters: card data supplies the effects):

* 613.1   characteristics: layers 1-7 (sublayers 7a-7d) in rank order 1..10 (`charPass`)
* 613.3   inside each layer, effects from characteristic-defining abilities (`isCDA`) first, then
          the others (`stepL`)
* 613.7   inside each group, timestamp order (`better` falls back to `ts`)
* 613.8a  dependency only inside one layer/sublayer and only between two CDA effects or two non-CDA
          effects (`depA`); 613.8b ready effects first; 613.8c re-evaluated after each application
          (`Depend.sched` recomputes `better dep c es` on the new characteristics and the remaining effects)
* 613.10  player-affecting effects: applied after the characteristics are determined, read them, in
          timestamp/dependency order (`pass`)
* 613.11  rule-affecting effects: applied after all other continuous effects; cost effects in the
          601.2f order (`costOrd`, a parameter), all others in timestamp/dependency order
-/
namespace CR.LayerPass
open CR
variable {χ π ρ : Type}

/-- 613.8a: e depends on o only if (a) same layer/sublayer and (c) both or neither from a CDA;
(b) "applying o changes e" is the card-data relation `dep` evaluated on the current characteristics -/
def depA (dep : χ → CEff χ → CEff χ → Bool) (isCDA : CEff χ → Bool) (c : χ) (e o : CEff χ) : Bool :=
  e.layer.rank == o.layer.rank && isCDA e == isCDA o && dep c e o

/-- apply one group with dependency scheduling (fuel = its size: every effect applied once) -/
def grp (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) : χ := (sched dep es.length c es).1

/-- 613.3: one layer (rank r): CDA effects first, then all other effects -/
def stepL (dep : χ → CEff χ → CEff χ → Bool) (isCDA : CEff χ → Bool) (es : List (CEff χ)) (c : χ) (r : Nat) : χ :=
  let L := es.filter (·.layer.rank == r)
  grp (depA dep isCDA) (grp (depA dep isCDA) c (L.filter isCDA)) (L.filter (! isCDA ·))

/-- 613.1: the characteristics = base with layers 1..10 (1-6, 7a-7d) applied in order -/
def charPass (dep : χ → CEff χ → CEff χ → Bool) (isCDA : CEff χ → Bool) (base : χ) (es : List (CEff χ)) : χ :=
  (List.range' 1 10).foldl (stepL dep isCDA es) base

/-- the whole pass: characteristics, then players (613.10), then rules (613.11) -/
structure Out (χ π ρ : Type) where
  ch : χ
  pl : π
  ru : ρ

def pass (dep : χ → CEff χ → CEff χ → Bool) (isCDA : CEff χ → Bool) (base : χ) (es : List (CEff χ))
    (pdep : π → CEff π → CEff π → Bool) (p0 : π) (pes : χ → List (CEff π))
    (rdep : ρ → CEff ρ → CEff ρ → Bool) (r0 : ρ) (res : χ → π → List (CEff ρ))
    (isCost : CEff ρ → Bool) (costOrd : List (CEff ρ) → List (CEff ρ)) : Out χ π ρ :=
  let c := charPass dep isCDA base es
  let p := grp pdep p0 (pes c)
  let rs := res c p
  let r := grp rdep r0 (rs.filter (! isCost ·))
  { ch := c, pl := p, ru := (costOrd (rs.filter isCost)).foldl (fun x e => e.f x) r }

/-! ## Theorems (all effect stores, all dependency relations) -/

/-- 613.8a (a): dependency never crosses layers or sublayers -/
theorem depA_same_layer (dep isCDA) (c : χ) (e o : CEff χ) (h : depA dep isCDA c e o = true) :
    e.layer.rank = o.layer.rank := by
  simp [depA] at h; exact h.1.1

/-- 613.8a (c): a CDA effect and a non-CDA effect are independent of each other -/
theorem depA_cda (dep isCDA) (c : χ) (e o : CEff χ) (h : depA dep isCDA c e o = true) :
    isCDA e = isCDA o := by
  simp [depA] at h; exact h.1.2

/-- 613.8a: otherwise the effect is independent -/
theorem depA_indep (dep isCDA) (c : χ) (e o : CEff χ) (h : e.layer.rank ≠ o.layer.rank ∨ isCDA e ≠ isCDA o) :
    depA dep isCDA c e o = false := by
  rcases h with h | h <;> simp [depA, h]

/-- the choice key of 613.8b: lower rank (ready < loop < waiting), then earlier timestamp -/
def keyLe (k : CEff χ → Nat) (x y : CEff χ) : Prop := k x < k y ∨ (k x = k y ∧ x.ts ≤ y.ts)

theorem takeBest_min (k : CEff χ → Nat) :
    ∀ (l : List (CEff χ)) e r,
      takeBest (fun x y => decide (k x < k y) || (k x == k y && decide (x.ts ≤ y.ts))) l = some (e, r) →
      ∀ z ∈ l, keyLe k e z
  | [], _, _, h => by simp [takeBest] at h
  | x :: xs, e, r, h => by
    unfold takeBest at h
    split at h
    · rename_i hn; simp at h; obtain ⟨rfl, rfl⟩ := h
      cases xs with
      | nil => intro z hz; simp at hz; subst hz; right; exact ⟨rfl, Nat.le_refl _⟩
      | cons z zs => obtain ⟨_, _, h2⟩ := takeBest_some _ z zs; rw [h2] at hn; cases hn
    · rename_i y r' hs
      have ih := takeBest_min k xs y r' hs
      split at h <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h
      · rename_i hb
        have hxy : keyLe k x y := by
          simp at hb; rcases hb with hb | ⟨h1, h2⟩
          · left; exact hb
          · right; exact ⟨h1, h2⟩
        intro z hz; simp at hz; rcases hz with rfl | hz
        · right; exact ⟨rfl, Nat.le_refl _⟩
        · have := ih z hz; unfold keyLe at *; omega
      · rename_i hb
        have hyx : keyLe k y x := by
          simp at hb; unfold keyLe; omega
        intro z hz; simp at hz; rcases hz with rfl | hz
        · exact hyx
        · exact ih z hz

/-- 613.8a/b: whenever some remaining effect of a group depends on no other remaining effect, the
effect applied next depends on no remaining effect (a dependent effect is never applied before the
effects it depends on while an independent one is waiting); among such effects the earliest
timestamp goes first (613.7) -/
theorem first_ready (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) (e : CEff χ) (r)
    (h : takeBest (better dep c es) es = some (e, r)) (x : CEff χ) (hx : x ∈ es) (hr : ready dep c es x = true) :
    ready dep c es e = true ∧ ∀ o ∈ es, o.ts ≠ e.ts → dep c e o = false := by
  have hm := takeBest_min (rank dep c es) es e r h x hx
  have hx0 : rank dep c es x = 0 := by simp [rank, hr]
  have he0 : rank dep c es e = 0 := by unfold keyLe at hm; omega
  have hre : ready dep c es e = true := by
    unfold rank at he0; split at he0
    · assumption
    · split at he0 <;> simp at he0
  refine ⟨hre, fun o ho hne => ?_⟩
  simp [ready] at hre
  have := hre o ho
  cases hd : dep c e o
  · rfl
  · simp [hd] at this; exact absurd this.symm (Ne.symm hne)

/-- 613.7 with 613.8: if every effect of a group is ready, the next applied has the least timestamp -/
theorem first_earliest (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) (e : CEff χ) (r)
    (h : takeBest (better dep c es) es = some (e, r)) (hall : ∀ x ∈ es, ready dep c es x = true) :
    ∀ z ∈ es, e.ts ≤ z.ts := by
  intro z hz
  have hm := takeBest_min (rank dep c es) es e r h z hz
  have he : e ∈ es := (takeBest_perm _ es e r h).subset (List.mem_cons_self ..)
  have h1 : rank dep c es e = 0 := by simp [rank, hall e he]
  have h2 : rank dep c es z = 0 := by simp [rank, hall z hz]
  unfold keyLe at hm; omega

/-- 613.8c: after each application the order of the remaining effects is re-evaluated: the next step
chooses by dependency computed on the NEW characteristics and the REMAINING effects -/
theorem reeval (dep : χ → CEff χ → CEff χ → Bool) (n : Nat) (c : χ) (es : List (CEff χ)) (e : CEff χ) (r)
    (h : takeBest (better dep c es) es = some (e, r)) :
    sched dep (n+1) c es = ((sched dep n (e.f c) r).1, e :: (sched dep n (e.f c) r).2) := by
  simp only [sched, h]

/-- 613.3: in every layer, CDA effects are applied first and then the other effects -/
theorem cda_first (dep isCDA) (es : List (CEff χ)) (c : χ) (r : Nat) :
    stepL dep isCDA es c r =
      grp (depA dep isCDA) (grp (depA dep isCDA) c ((es.filter (·.layer.rank == r)).filter isCDA))
        ((es.filter (·.layer.rank == r)).filter (! isCDA ·)) := rfl

/-- every effect of a group is applied exactly once -/
theorem grp_all (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) :
    (sched dep es.length c es).2.Perm es ∧
    grp dep c es = (sched dep es.length c es).2.foldl (fun c e => e.f c) c :=
  ⟨sched_perm dep _ c es (Nat.le_refl _), sched_result dep _ c es⟩

/-- 613.10: player-affecting effects never change characteristics; they are applied after the
characteristics are determined and read the determined characteristics -/
theorem players_after (dep isCDA base es pdep p0 pes rdep r0 res isCost costOrd) :
    (pass (χ := χ) (π := π) (ρ := ρ) dep isCDA base es pdep p0 pes rdep r0 res isCost costOrd).ch = charPass dep isCDA base es ∧
    (pass dep isCDA base es pdep p0 pes rdep r0 res isCost costOrd).pl = grp pdep p0 (pes (charPass dep isCDA base es)) :=
  ⟨rfl, rfl⟩

/-- 613.10: player effects do not depend on rule-affecting effects (they are fixed before those apply) -/
theorem players_ignore_rules (dep isCDA base es pdep p0 pes rdep r0 res res' isCost isCost' costOrd costOrd') :
    (pass (χ := χ) (π := π) (ρ := ρ) dep isCDA base es pdep p0 pes rdep r0 res isCost costOrd).pl =
    (pass dep isCDA base es pdep p0 pes rdep r0 res' isCost' costOrd').pl := rfl

/-- 613.11: rule-affecting effects apply after all other continuous effects (they read the final
characteristics and player state); non-cost ones in timestamp/dependency order, then the cost ones
in the 601.2f order -/
theorem rules_last (dep isCDA base es pdep p0 pes rdep r0 res isCost costOrd) :
    let o := pass (χ := χ) (π := π) (ρ := ρ) dep isCDA base es pdep p0 pes rdep r0 res isCost costOrd
    o.ru = (costOrd ((res o.ch o.pl).filter isCost)).foldl (fun x e => e.f x)
             (grp rdep r0 ((res o.ch o.pl).filter (! isCost ·))) := rfl

end CR.LayerPass

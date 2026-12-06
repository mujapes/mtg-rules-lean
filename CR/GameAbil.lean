import CR.GameStatic
/-!
# 613.1f layer 6 on the combined game: abilities are COMPUTED, keyword counters included

* 122.1b a keyword counter gives its keyword; it is an ability-granting effect, so it lives
         in layer 6 together with grant/lose effects
* 613.1f layer 6 = ability-adding effects, keyword counters, ability-removing effects, in
         timestamp order (613.7); 613.7c each counter has its own timestamp (ctrTs object keyword)
         so "loses all abilities" removes counter keywords placed EARLIER, not ones placed later.
         (No hole: 613.1f + 613.7c decide it.)
* 611.3a recomputed from printed + counters each time: nothing is remembered.
`printed` (keyword bits per object), `effs` (layer-6 effects on bitmasks) and `ctrTs` are data.
-/
namespace CR.Gm
open CR

/-- 122.1b/613.1f: each keyword counter (bit k < 32 of kwc) is a layer-6 grant with its own timestamp -/
def ctrEffs (ctrTs : Nat → Nat → Nat) (o : GO) : List (CEff Nat) :=
  ((List.range 32).filter (fun k => o.p.kwc.testBit k)).map fun k => ⟨.ability, ctrTs o.p.id k, 0, (· ||| 2 ^ k)⟩

/-- GAPS 131 / 701.60c: a designation's abilities are a layer-6 grant, there exactly while the
object has the designation (none after a zone change: Perm.reborn clears des). Timestamp: the
object's (613.7d); own judgement, see HOLES-FILLED -/
def desEffs (o : GO) : List (CEff Nat) :=
  if o.p.desKw == 0 then [] else [⟨.ability, o.p.ts, 0, (· ||| o.p.desKw)⟩]

def kwOf (printed : Nat → Nat) (effs : List (Nat × CEff Nat)) (ctrTs : Nat → Nat → Nat) (o : GO) : Nat :=
  chars (printed o.p.id) (ctrEffs ctrTs o ++ desEffs o ++ (effs.filter (·.1 == o.p.id)).map (·.2))

def refreshK (printed : Nat → Nat) (effs : List (Nat × CEff Nat)) (ctrTs : Nat → Nat → Nat) (g : Game) : Game :=
  { g with objs := g.objs.map fun o =>
      if o.zone == .battlefield then { o with p := { o.p with kw := kwOf printed effs ctrTs o } } else o }

/-- recomputing twice = once -/
theorem refreshK_idem (printed effs ctrTs) (g : Game) :
    refreshK printed effs ctrTs (refreshK printed effs ctrTs g) = refreshK printed effs ctrTs g := by
  unfold refreshK; simp only [List.map_map]; congr 1; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split <;> simp_all [kwOf, ctrEffs, desEffs, SB.Perm.desKw]

/-- 613.1f/613.7: the effect sorted last decides — if no other effect may come after `L`,
characteristics are `L.f` of something; a constant effect (loses all abilities -> 0) wins. -/
theorem last_const {χ} (base : χ) (es : List (CEff χ)) (L : CEff χ) (c : χ) (hL : L ∈ es)
    (hf : ∀ x, L.f x = c) (hlast : ∀ e ∈ es, e ≠ L → before L e = false) : chars base es = c := by
  have hp := order_sorted es
  have hm : L ∈ order es := (order_perm es).mem_iff.mpr hL
  obtain ⟨s, t, hst⟩ := List.append_of_mem hm
  -- the last sorted element z equals L (as a value)
  have key : ∃ init z, order es = init ++ [z] ∧ z = L := by
    rcases List.eq_nil_or_concat t with rfl | ⟨ys, z, rfl⟩
    · exact ⟨s, L, by simpa using hst, rfl⟩
    · refine ⟨s ++ L :: ys, z, by rw [hst]; simp, ?_⟩
      have hp' := hp; rw [hst] at hp'
      have hz : before L z = true := by
        have h2 := (List.pairwise_append.mp hp').2.1
        exact (List.pairwise_cons.mp h2).1 z (by simp)
      have hze : z ∈ es := (order_perm es).mem_iff.mp (by rw [hst]; simp)
      by_cases h : z = L
      · exact h
      · rw [hlast z hze h] at hz; exact absurd hz Bool.false_ne_true
  obtain ⟨init, z, he, hz⟩ := key
  subst hz; unfold chars; rw [he]; simp [List.foldl_append, hf]

/-- same argument, any property the last effect always produces -/
theorem last_prop {χ} (base : χ) (es : List (CEff χ)) (L : CEff χ) (P : χ → Prop) (hL : L ∈ es)
    (hf : ∀ x, P (L.f x)) (hlast : ∀ e ∈ es, e ≠ L → before L e = false) : P (chars base es) := by
  have hp := order_sorted es
  have hm : L ∈ order es := (order_perm es).mem_iff.mpr hL
  obtain ⟨s, t, hst⟩ := List.append_of_mem hm
  have key : ∃ init z, order es = init ++ [z] ∧ z = L := by
    rcases List.eq_nil_or_concat t with rfl | ⟨ys, z, rfl⟩
    · exact ⟨s, L, by simpa using hst, rfl⟩
    · refine ⟨s ++ L :: ys, z, by rw [hst]; simp, ?_⟩
      have hp' := hp; rw [hst] at hp'
      have hz : before L z = true := by
        have h2 := (List.pairwise_append.mp hp').2.1
        exact (List.pairwise_cons.mp h2).1 z (by simp)
      have hze : z ∈ es := (order_perm es).mem_iff.mp (by rw [hst]; simp)
      by_cases h : z = L
      · exact h
      · rw [hlast z hze h] at hz; exact absurd hz Bool.false_ne_true
  obtain ⟨init, z, he, hz⟩ := key
  subst hz; unfold chars; rw [he]; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact hf _

/-- 613.1f: a loses-all effect later than every counter and every other layer-6 effect leaves
no keywords, counter keywords included -/
theorem loses_all_kw (printed effs ctrTs) (o : GO) (L : CEff Nat) (hL : L ∈ (effs.filter (·.1 == o.p.id)).map (·.2))
    (h0 : ∀ x, L.f x = 0)
    (hlast : ∀ e ∈ ctrEffs ctrTs o ++ desEffs o ++ (effs.filter (·.1 == o.p.id)).map (·.2), e ≠ L → before L e = false) :
    kwOf printed effs ctrTs o = 0 :=
  last_const _ _ L 0 (List.mem_append_right _ hL) h0 hlast

/-- 613.7c: a keyword counter placed after every other layer-6 effect (e.g. after a
"loses all abilities") still grants its keyword -/
theorem counter_after_loss (printed effs ctrTs) (o : GO) (k : Nat) (hk : k < 32)
    (hc : o.p.kwc.testBit k = true)
    (hlast : ∀ e ∈ ctrEffs ctrTs o ++ desEffs o ++ (effs.filter (·.1 == o.p.id)).map (·.2),
      e ≠ ⟨.ability, ctrTs o.p.id k, 0, (· ||| 2 ^ k)⟩ → before ⟨.ability, ctrTs o.p.id k, 0, (· ||| 2 ^ k)⟩ e = false) :
    (kwOf printed effs ctrTs o).testBit k = true := by
  apply last_prop _ _ _ (fun x => x.testBit k = true) _ (fun x => by simp [Nat.testBit_or, Nat.testBit_two_pow_self]) hlast
  apply List.mem_append_left; apply List.mem_append_left
  simp only [ctrEffs, List.mem_map, List.mem_filter, List.mem_range]; exact ⟨k, ⟨hk, hc⟩, rfl⟩

/-! ## Layer 6 joined to the SBA window (611.3a: recomputed before every check) -/

theorem μ_refreshK (printed effs ctrTs) (g : Game) : μ (refreshK printed effs ctrTs g) = μ g := by
  unfold μ M refreshK; simp only [List.map_map]
  congr 2; apply List.map_congr_left; intro o _; simp only [Function.comp]; split <;> rfl

/-- all computed characteristics: layer 6 keywords, then layers 7a-d P/T (statics + durations) -/
def refreshAll (printed : Nat → Nat) (keffs : List (Nat × CEff Nat)) (ctrTs : Nat → Nat → Nat)
    (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (g : Game) : Game :=
  refreshS base sab ds (refreshK printed keffs ctrTs g)

theorem μ_refreshAll (printed keffs ctrTs base sab ds) (g : Game) :
    μ (refreshAll printed keffs ctrTs base sab ds g) = μ g := by
  unfold refreshAll refreshS; rw [μ_refresh, μ_refreshK]

/-- 117.5/704.3 window with BOTH keyword and P/T layers recomputed every SBA round: terminates -/
def wsysAll (printed keffs ctrTs base sab ds) (abil : GO → List GPat) :=
  wsysR (refreshAll printed keffs ctrTs base sab ds) (μ_refreshAll printed keffs ctrTs base sab ds) abil

end CR.Gm

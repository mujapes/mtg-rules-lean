import CR.PTLayered
/-!
# R90: 613.1g, 613.4d, 613.9 on the layer machine (CR.Layers `before`/`chars`, CR.PTLayered `rStaged`)
-/
namespace CR.Cov613
open CR

variable {χ : Type}

def isL7 (L : Layer) : Bool := L == .ptCDA || L == .ptSet || L == .ptMod || L == .ptSwitch

/-- 613.1g: every power/toughness effect (layer 7, any sublayer) is ordered after every effect of
layers 1-6, whatever the timestamps -/
theorem l7_after (a b : CEff χ) (ha : isL7 a.layer = false) (hb : isL7 b.layer = true) :
    before a b = true ∧ before b a = false := by
  rcases a with ⟨la, _, _, _, _⟩; rcases b with ⟨lb, _, _, _, _⟩
  cases la <;> cases lb <;> simp_all [isL7, before, Layer.rank]

/-- 613.1g: in the applied order (CR.chars), no layer-7 effect precedes a layer 1-6 effect -/
theorem l7_last (es : List (CEff χ)) :
    (order es).Pairwise (fun a b => ¬ (isL7 a.layer = true ∧ isL7 b.layer = false)) := by
  refine (order_sorted es).imp ?_
  intro a b hab ⟨ha, hb⟩
  exact Bool.noConfusion (hab.symm.trans (l7_after b a hb ha).2)

/-- 613.4d: a switching effect (7d) is applied after every modifying effect (7c), whatever the
timestamps -/
theorem switch_after_mod (a b : CEff χ) (ha : a.layer = .ptMod) (hb : b.layer = .ptSwitch) :
    before a b = true ∧ before b a = false := by
  simp [before, ha, hb, Layer.rank]

/-- 613.4d: in the staged P/T machine the switch sublayer takes the 7c result (effects and
counters, 613.4c) as its input -/
theorem switch_takes_7c (base sab ds) (E : Gm.Game) :
    PTLayered.rStaged base sab ds E = PTLayered.stage sab ds E .ptSwitch (PTLayered.ctrAdd
      (PTLayered.stage sab ds E .ptMod (PTLayered.stage sab ds E .ptSet
        (PTLayered.stage sab ds E .ptCDA (fun o => base o.p.id))))) := rfl

/-- 613.9: one effect overrides another: of two effects in the same layer, a later one that sets
the characteristic outright decides the result, whatever the earlier one did -/
theorem later_overrides (base v : χ) (a b : CEff χ) (hl : a.layer = b.layer) (ht : a.ts < b.ts)
    (hv : ∀ c, b.f c = v) : chars base [a, b] = v := by
  have h : before a b = true := by simp [before, hl, ht]
  simp [chars, order, List.mergeSort, List.merge, h, hv]

/-- 613.9: the result of the earlier effect can decide what the later one does (the later effect
reads it) -/
theorem later_reads_earlier (base : χ) (a b : CEff χ) (hl : a.layer = b.layer) (ht : a.ts < b.ts) :
    chars base [a, b] = b.f (a.f base) := by
  have h : before a b = true := by simp [before, hl, ht]
  simp [chars, order, List.mergeSort, List.merge, h]
end CR.Cov613

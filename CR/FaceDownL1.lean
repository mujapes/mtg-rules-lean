import CR.FaceDownLayers
import CR.CopyCopiable
/-!
# 708.2a / 613.2b: the face-down readers ARE the layer-1 face-down step

Face down is the last step of layer 1 (`Gm.fdP` inside `Gm.l1`: profile P/T as the copiable set value `cpt`,
profile keyword parameters). The face-down branches of the other readers are that step, not own rules:
* `kwpBase_l1`: the keyword-parameter base (layer 6) is layer 1's list in every case (face-down branch included)
* `ptB_fd`: the layer-7 base of a face-down object is its profile P/T (= ptFD's base)
* `ptFD_l1`: the face-down P/T rule `FaceDownLayers.ptFD` = latest P/T-setting effect over the layer-1 base `ptB`
  for every face-down object (equivalence with the layer-1 path; face-up objects keep ptCre)
-/
namespace CR.FaceDownL1
open CR CR.Gm CR.PTRuntime CR.FaceDownLayers

theorem down_find (g : Game) (i : Nat) (h : downNow g i = true) : ∃ e, g.down.find? (·.1 == i) = some e := by
  have : (g.down.find? (·.1 == i)).isSome = true := by
    rw [List.find?_isSome]; simpa [downNow] using h
  exact Option.isSome_iff_exists.mp this

/-- 708.2a/613.2b: the keyword-parameter base is layer 1's list; its face-down branch is the face-down step -/
theorem kwpBase_l1 (g : Game) (o : GO) : kwpBase g o = (l1 g o.p).kwp := by
  unfold kwpBase; split
  · rename_i hd
    obtain ⟨e, he⟩ := down_find g o.p.id hd
    have hh : l1Hit g o.p.id = true := by
      unfold l1Hit; simp only [downNow] at hd; simp [hd]
    simp only [l1, hh, if_true]; unfold fdP; rw [he]; rfl
  · rfl

/-- 708.2a: the layer-7 base of a face-down object is its profile's P/T -/
theorem ptB_fd (base : Nat → Int × Int) (g : Game) (o : GO) (prof) (hf : g.objs.find? (·.p.id == o.p.id) = some o)
    (hd : downOf g o.p.id = some prof) : ptB base g o.p.id = prof.1 := by
  obtain ⟨e, he⟩ : ∃ e, g.down.find? (·.1 == o.p.id) = some e := by
    unfold downOf at hd; cases h : g.down.find? (·.1 == o.p.id) <;> simp_all
  have : e.2 = prof := by unfold downOf at hd; rw [he] at hd; simpa using hd
  rw [CopyCopiable.ptB_down base g o e hf he, this]

/-- EQUIVALENCE (708.2a/613.2b/613.4b): for a face-down object the face-down P/T rule is the latest
P/T-setting effect over the layer-1 base ptB (the face-down step of layer 1), for every `base` -/
theorem ptFD_l1 (base : Nat → Int × Int) (g : Game) (o : GO) (prof) (hf : g.objs.find? (·.p.id == o.p.id) = some o)
    (hd : downOf g o.p.id = some prof) :
    ptFD g o = match lastSet g o.p.id with
      | some v => (v.1.toNat, v.2)
      | none => ((ptB base g o.p.id).1.toNat, (ptB base g o.p.id).2) := by
  rw [ptB_fd base g o prof hf hd]; unfold ptFD; rw [hd]; rfl

end CR.FaceDownL1

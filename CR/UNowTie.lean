import CR.LayerType
/-!
# 613.7 keys on the ONE pass with everything present (own effects of every object, every store row)

`UNow.uEs own rs` is the list the pass schedules: per layer, own effects and store rows in 613.7 order. The
theorems here are stated for ANY game: no hypothesis on the store or on own effects.
-/
namespace CR.UNowTie
open CR CR.Gm CR.UNow CR.LayerMap

/-- THEOREM (613.7n on the pass, general): in any game, for the object read, in every layer's 613.7 list of the
pass, a store row from a resolving spell or ability (`res`) is never placed before a store row from a static
ability with the same timestamp, whatever other rows and own effects are present -/
theorem static_before_res (g : Game) (o : GO) (r : Nat) (a b : URow) (ka kb : Nat)
    (hab : [URow.ce kb b, URow.ce ka a].Sublist (order ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r))))
    (hl : a.layer = b.layer) (ht : a.ts = b.ts) (hra : a.res = false) (hrb : b.res = true) : False :=
  tie_apnap_order _ (URow.ce ka a) (URow.ce kb b) hab (by simp [URow.ce, hl]) (by simp [URow.ce, ht])
    (by simp [URow.ce, hra, hrb])

/-- THEOREM (613.7 on the pass, general): in any game a store row with an earlier timestamp is never placed after
one of the same layer with a later timestamp in the pass's 613.7 list -/
theorem earlier_ts_first (g : Game) (o : GO) (r : Nat) (a b : URow) (ka kb : Nat)
    (hab : [URow.ce kb b, URow.ce ka a].Sublist (order ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r))))
    (hl : a.layer = b.layer) (ht : a.ts < b.ts) : False := by
  have := (order_sorted _).sublist hab
  simp [List.pairwise_cons, before, URow.ce, hl] at this
  omega

/-- the pass's input for layer r is exactly that layer's 613.7 list (613.1: layers in rank order) -/
theorem uEs_filter (own : List (CEff (M CV))) (rs : List URow) (r : Nat) (hr : r ∈ List.range' 1 10) :
    (uEs own rs).filter (·.layer.rank == r) = order ((own ++ uCes rs).filter (·.layer.rank == r)) := by
  rw [filter_flatMap_range _ _ r hr]


theorem own_mem (g : Game) (o : GO) (e : CEff (M CV)) (h : e ∈ uOwn g o) :
    ∃ x b e0, e0 ∈ uOwnOf g x ∧ e = mark b (lift x.p.id e0) := by
  unfold uOwn at h; rcases List.mem_append.1 h with h | h
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact ⟨o, true, e0, h0, rfl⟩
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact ⟨x, false, e0, h0, rfl⟩

/-- every effect of the pass in a layer after 5 keeps every object's colour -/
theorem late_keeps_col (g : Game) (o : GO) (e : CEff (M CV)) (he : e ∈ uOwn g o ++ uCes (uRows g))
    (hr : 6 ≤ e.layer.rank) (m : M CV) (i : Nat) : (e.f m i).col = (m i).col := by
  rcases List.mem_append.1 he with h | h
  · obtain ⟨x, b, e0, h0, rfl⟩ := own_mem g o e h
    simp only [mark, lift] at hr ⊢
    split
    · rcases own_cases g x e0 h0 with ⟨e1, rfl⟩ | ⟨w, _, rfl⟩ | ⟨e1, rfl⟩ | ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;>
        simp_all [onF, Layer.rank]
    · rfl
  · obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ _ h
    simp only [URow.ce] at hr ⊢
    have hm : r ∈ uRows g := List.mem_of_getElem? hk
    simp only [URow.g]; split
    · rcases uRows_kinds g r hm with ⟨t, _, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1
      · simp [uTr, Layer.rank] at hr
      · rcases uC_form g r h1 (m i) with e | ⟨v, e⟩ <;> rw [e]
      · obtain ⟨s, l, e⟩ := uX_form g r h1 (m i); rw [e]
      · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 (m i)
        have : r.layer = .color := by
          simp only [List.mem_filterMap] at h1; obtain ⟨l, _, hl⟩ := h1
          unfold uN at hl; split at hl <;> (try split at hl) <;> simp at hl <;> (try (obtain ⟨_, rfl⟩ := hl; rfl)) <;> (try (rw [← hl.2]))
        rw [this] at hr; simp [Layer.rank] at hr
      · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 (m i); rw [e]
      · obtain ⟨l, e⟩ := uP_form g r h1 (m i); rw [e]
      · obtain ⟨a, b, x, e⟩ := uA_form g r h1 (m i); rw [e]
    · rfl

/-- THEOREM (613.1e on the pass, general: any own effects, any store rows): an object's colour is the colour after
the pass's layers 1-5 (layer 5 applied to the layer-4 result); layers 6-7 never change it -/
theorem col_layer5 (g : Game) (s : SB.Perm) :
    colNow g s = (((List.range' 1 5).foldl (LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g))
      (uEs (uOwn g (goOf g s)) (uRows g))) (uBase g.tbase g (goOf g s))) s.id).col := by
  unfold colNow uNow uPass LayerPass.charPass
  rw [show List.range' 1 10 = List.range' 1 5 ++ [6, 7, 8, 9, 10] from rfl, List.foldl_append]
  generalize (List.range' 1 5).foldl _ _ = c0
  have step : ∀ c (r : Nat), 6 ≤ r → ((LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g))
      (uEs (uOwn g (goOf g s)) (uRows g)) c r) s.id).col = (c s.id).col := by
    intro c r hr
    have keep : ∀ L : List (CEff (M CV)), (∀ e ∈ L, e ∈ uEs (uOwn g (goOf g s)) (uRows g) ∧ e.layer.rank = r) →
        ∀ e ∈ L, ∀ x : M CV, (fun m : M CV => (m s.id).col) (e.f x) = (fun m : M CV => (m s.id).col) x := by
      intro L hL e he x
      obtain ⟨h1, h2⟩ := hL e he
      exact late_keeps_col g _ e (mem_uEs _ _ e h1) (by omega) x s.id
    unfold LayerPass.stepL
    rw [PassSim.grp_pres (fun m : M CV => (m s.id).col) _ _ _ (keep _ (fun e he => by
          simp only [List.mem_filter] at he; exact ⟨he.1.1, by simpa using he.1.2⟩)),
        PassSim.grp_pres (fun m : M CV => (m s.id).col) _ _ _ (keep _ (fun e he => by
          simp only [List.mem_filter] at he; exact ⟨he.1.1, by simpa using he.1.2⟩))]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [step _ 10 (by omega), step _ 9 (by omega), step _ 8 (by omega), step _ 7 (by omega), step _ 6 (by omega)]

end CR.UNowTie

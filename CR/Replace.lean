/-!
# CR 614-616 — Replacement effects

* 614.1  a replacement effect watches for an event and replaces it (or part of it)
* 614.6  the replaced event never happens; the modified event happens instead
         (it may be "nothing": the event is prevented/skipped, 614.10, 615)
* 614.5  a replacement effect gets only one opportunity to affect an event
* 616.1  if several apply, the affected object's controller / affected player chooses
         one, then the rest are checked again against the modified event;
         616.1a-e: self-replacement effects first, then control-on-ETB, copy-on-ETB,
         back-face-ETB, then any other (encoded as `tier`, lower goes first)

Events are abstract (`ε`); the machinery is card-independent.
-/

namespace CR

structure Rep (ε : Type) where
  tag     : Nat                 -- identity (for "only once", 614.5)
  tier    : Nat                 -- 616.1a-e ordering class
  applies : ε → Bool
  rewrite : ε → Option ε        -- none: the event is replaced by nothing

variable {ε : Type}

/-- candidates the chooser may pick now: applicable, and of the lowest tier present (616.1) -/
def cands (rs : List (Rep ε)) (e : ε) : List (Rep ε) :=
  let app := rs.filter (·.applies e)
  let lo := (app.map (·.tier)).foldl min (app.head?.map (·.tier) |>.getD 0)
  app.filter (·.tier == lo)

/-- Process an event through the replacement effects (616.1 loop). `pick` is the
affected player's choice (an index into the allowed candidates). Returns the event that
actually happens (or none) and the replacement effects not yet used. -/
def replaceF (pick : List (Rep ε) → ε → Nat) : Nat → List (Rep ε) → ε → Option ε × List (Rep ε)
  | 0, rs, e => (some e, rs)
  | n + 1, rs, e =>
    match cands rs e with
    | [] => (some e, rs)
    | c :: cs =>
      let r := (c :: cs).getD (pick (c :: cs) e) c
      let rest := rs.filter (·.tag != r.tag)
      match r.rewrite e with
      | none => (none, rest)
      | some e' => replaceF pick n rest e'

/-- fuel = number of effects: each step uses one up (614.5), so this many steps suffice -/
def replace (pick : List (Rep ε) → ε → Nat) (rs : List (Rep ε)) (e : ε) : Option ε × List (Rep ε) :=
  replaceF pick rs.length rs e

/-! ## Theorems -/

/-- 614.5: the unused list only ever shrinks — each replacement effect is used at most
once on an event, so processing always terminates (by construction above). -/
theorem replaceF_sublist (pick : List (Rep ε) → ε → Nat) (n : Nat) :
    ∀ (rs : List (Rep ε)) (e : ε), (replaceF pick n rs e).2.Sublist rs := by
  induction n with
  | zero => intro rs e; simp [replaceF]
  | succ n ih =>
    intro rs e; simp only [replaceF]
    split
    · simp
    ·
      split
      · exact List.filter_sublist
      · exact (ih _ _).trans List.filter_sublist

theorem replace_sublist (pick : List (Rep ε) → ε → Nat) (rs : List (Rep ε)) (e : ε) :
    (replace pick rs e).2.Sublist rs := replaceF_sublist pick _ rs e

/-- 614.1/616.1: if no replacement effect applies, the event happens unchanged. -/
theorem replace_none_apply (pick : List (Rep ε) → ε → Nat) (rs : List (Rep ε)) (e : ε)
    (h : ∀ r ∈ rs, r.applies e = false) : (replace pick rs e).1 = some e := by
  have hc : cands rs e = [] := by
    unfold cands; simp only
    have : rs.filter (·.applies e) = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
    simp [this]
  unfold replace; cases rs.length with
  | zero => simp [replaceF]
  | succ n => simp [replaceF, hc]

/-- 616.1a-e: the chosen effect always comes from the lowest tier among the applicable
ones — e.g. a self-replacement effect is applied before any other kind. -/
theorem cands_lowest (rs : List (Rep ε)) (e : ε) (r : Rep ε) (hr : r ∈ cands rs e) :
    r.applies e = true ∧ ∀ q ∈ rs, q.applies e = true → r.tier ≤ q.tier := by
  unfold cands at hr
  simp only [List.mem_filter, beq_iff_eq] at hr
  obtain ⟨⟨hm, ha⟩, ht⟩ := hr
  refine ⟨ha, fun q hq hqa => ?_⟩
  rw [ht]
  have hqm : q ∈ rs.filter (·.applies e) := List.mem_filter.mpr ⟨hq, hqa⟩
  generalize rs.filter (·.applies e) = app at hqm
  -- the fold computes a minimum over the tiers of `app`
  have key : ∀ (l : List (Rep ε)) (a : Nat), (l.map (·.tier)).foldl min a ≤ a ∧
      ∀ x ∈ l, (l.map (·.tier)).foldl min a ≤ x.tier := by
    intro l; induction l with
    | nil => intro a; simp
    | cons y t ih =>
      intro a; simp only [List.map_cons, List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (min a y.tier)
      refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans h1 (Nat.min_le_right _ _)
      · exact h2 x hx
  exact (key app _).2 q hqm

end CR

namespace CR
variable {ε : Type}

theorem foldl_min_mem : ∀ (l : List Nat) (a : Nat), l.foldl min a = a ∨ l.foldl min a ∈ l
  | [], a => Or.inl rfl
  | x :: t, a => by
    simp only [List.foldl_cons]
    rcases foldl_min_mem t (min a x) with h | h
    · rw [h]; rcases Nat.le_total a x with hx | hx
      · left; exact Nat.min_eq_left hx
      · right; rw [Nat.min_eq_right hx]; exact List.mem_cons_self
    · right; exact List.mem_cons_of_mem _ h

theorem cands_sub (rs : List (Rep ε)) (e : ε) (r : Rep ε) (h : r ∈ cands rs e) : r ∈ rs := by
  unfold cands at h; simp only [List.mem_filter] at h; exact h.1.1

/-- if any effect applies, there is a candidate (the minimum tier is attained) -/
theorem cands_nonempty (rs : List (Rep ε)) (e : ε) (q : Rep ε) (hq : q ∈ rs) (ha : q.applies e = true) :
    cands rs e ≠ [] := by
  unfold cands; simp only
  generalize happ : rs.filter (·.applies e) = app
  have hqm : q ∈ app := happ ▸ List.mem_filter.mpr ⟨hq, ha⟩
  cases app with
  | nil => simp at hqm
  | cons y t =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some, List.map_cons, List.foldl_cons, Nat.min_self]
    intro hnil
    rcases foldl_min_mem (t.map (·.tier)) y.tier with h | h
    · have : y ∈ List.filter (fun x => x.tier == (t.map (·.tier)).foldl min y.tier) (y :: t) := by
        simp [h]
      rw [hnil] at this; simp at this
    · obtain ⟨z, hz, hzt⟩ := List.mem_map.mp h
      have : z ∈ List.filter (fun x => x.tier == (t.map (·.tier)).foldl min y.tier) (y :: t) := by
        simp [hz, hzt]
      rw [hnil] at this; simp at this

theorem getD_mem {β : Type} (l : List β) (i : Nat) (d : β) (hd : d ∈ l) : l.getD i d ∈ l := by
  unfold List.getD
  cases h : l[i]? with
  | none => simpa using hd
  | some x => simpa using List.mem_of_getElem? h

/-- 614.5 + 616.1 complete: with enough steps (one per effect), processing ends with no
remaining replacement effect applicable to the event that finally happens. -/
theorem replaceF_settled (pick : List (Rep ε) → ε → Nat) (n : Nat) :
    ∀ (rs : List (Rep ε)) (e e' : ε), rs.length ≤ n → (replaceF pick n rs e).1 = some e' →
      ∀ r ∈ (replaceF pick n rs e).2, r.applies e' = false := by
  induction n with
  | zero =>
    intro rs e e' hl h r hr
    have : rs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    subst this; simp [replaceF] at hr
  | succ n ih =>
    intro rs e e' hl h r hr
    simp only [replaceF] at h hr
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h; subst h
      simp only [hc] at hr
      cases hra : r.applies e
      · rfl
      · exact absurd hc (cands_nonempty rs e r hr hra)
    · next c cs hc =>
      simp only [hc] at hr
      split at h
      · simp at h
      · next e2 he2 =>
        simp only [he2] at hr
        have hmem : (c :: cs).getD (pick (c :: cs) e) c ∈ rs :=
          cands_sub rs e _ (by rw [hc]; exact getD_mem _ _ _ List.mem_cons_self)
        have hlt : (rs.filter (·.tag != ((c :: cs).getD (pick (c :: cs) e) c).tag)).length < rs.length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨_, hmem, by simp⟩
        exact ih _ e2 e' (by omega) h r hr

theorem replace_settled (pick : List (Rep ε) → ε → Nat) (rs : List (Rep ε)) (e e' : ε)
    (h : (replace pick rs e).1 = some e') : ∀ r ∈ (replace pick rs e).2, r.applies e' = false :=
  replaceF_settled pick _ rs e e' (Nat.le_refl _) h

/-- If each row preserves an event property whenever it produces an event,
every surviving result of the replacement loop has that property. -/
theorem replaceF_preserves (pick : List (Rep ε) → ε → Nat) (P : ε → Prop)
    (fuel : Nat) (rows : List (Rep ε)) (initial result : ε)
    (holds : P initial)
    (preserves : ∀ row ∈ rows, ∀ e out, P e → row.rewrite e = some out → P out)
    (outcome : (replaceF pick fuel rows initial).1 = some result) : P result := by
  induction fuel generalizing rows initial with
  | zero =>
    simp only [replaceF, Option.some.injEq] at outcome
    exact outcome ▸ holds
  | succ remaining ih =>
    simp only [replaceF] at outcome
    split at outcome
    · simp only [Option.some.injEq] at outcome
      exact outcome ▸ holds
    · rename_i first rest candidates
      let row := (first :: rest).getD (pick (first :: rest) initial) first
      have member : row ∈ rows := cands_sub rows initial row (by
        rw [candidates]
        exact getD_mem _ _ _ (by simp))
      change (match row.rewrite initial with
        | none => (none, rows.filter (fun r : Rep ε => r.tag != row.tag))
        | some next => replaceF pick remaining (rows.filter (fun r : Rep ε => r.tag != row.tag)) next).1 = some result at outcome
      cases chosen : row.rewrite initial with
      | none => simp [chosen] at outcome
      | some next =>
        rw [chosen] at outcome
        exact ih _ _ (preserves row member initial next holds chosen)
          (fun r hr => preserves r (List.mem_filter.mp hr).1) outcome

end CR

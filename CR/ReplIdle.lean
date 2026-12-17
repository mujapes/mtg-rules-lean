import CR.ReplRules
/-!
# Core item 2: the old regeneration / shield-counter branch of destroy is idle on the loop

701.19a regeneration shields and 122.1c shield counters are rows of the game's one list (ReplGame.derived).
The effect's destroy instruction keeps Gm.destroyZ as the instruction-as-written, run only when the one
step's outcome is the UNCHANGED destruction. THEOREM `fallback_idle`: then the permanent has neither a live
regeneration shield nor a shield counter, so destroyZ's own replacement branch is never taken: every
regeneration / shield replacement of an effect's destruction happens through `repl`.
-/
namespace CR.ReplIdle
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame CR.ReplRules

def isD (t : Nat) : REv → Bool
  | .destroy i => i == t
  | _ => false

theorem isD_eq {t : Nat} {e : REv} (h : isD t e = true) : e = .destroy t := by
  cases e <;> simp_all [isD]

theorem mem_stored {g : Game} {r : Rep REv} (h : r ∈ stored g) :
    ∃ k rr, r = rowRep g (3 * k) rr := by
  unfold stored at h
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h
  cases hq : parse p.1 with
  | none => rw [hq] at hp; cases hp
  | some rr => rw [hq] at hp; exact ⟨p.2, rr, (Option.some.inj hp).symm⟩

theorem mem_rows {g : Game} {r : Rep REv} (h : r ∈ rows g) :
    (∃ k rr, r = rowRep g (3 * k) rr) ∨ (∃ o, r = regRow g o) ∨ (∃ o, r = shRow o) := by
  unfold rows derived at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with h | ⟨o, _, rfl⟩ | ⟨o, _, rfl⟩
  · exact .inl (mem_stored h)
  · exact .inr (.inl ⟨o, rfl⟩)
  · exact .inr (.inr ⟨o, rfl⟩)

/-- 119.10: a zero life gain offers no replacement, even if the
player has an applicable life-gain replacement for positive amounts. -/
theorem zero_life_no_row (g : Game) (source player : Nat) (r : Rep REv) (present : r ∈ rows g) :
    r.applies (.prim source (.life player 0)) = false := by
  rcases mem_rows present with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp [rowRep, pmatchG, pmatch, nullP]
  · rfl
  · rfl

theorem zero_life_effect (g : Game) (source player : Nat) :
    (replT (.prims source [.life player 0])).run g = g := by
  change (evT (fun _ => some (.prim source (.life player 0)))
    (dkG (fun i z => .move i z) (fun _ => .prims source []))
    (.primsK source [.life player 0])).run g = g
  rw [evT_none]
  · simp [EffI.run, primD, prim]
  · intro e event r present
    cases event
    exact zero_life_no_row g source player r present
  · intro e event
    cases event
    rfl

/-- no stored row turns a non-destruction into a destruction -/
theorem rw_noD (rr : RRow) (t : Nat) (e e' : REv) (he : isD t e = false) (h : rw rr e = some e') : isD t e' = false := by
  unfold rw at h
  split at h
  all_goals (try simp only at h)
  all_goals (try split at h)
  all_goals (try (cases h; done))
  all_goals (cases h; first | exact he | rfl | simp [isD])

theorem row_noD {g : Game} {r : Rep REv} (hr : r ∈ rows g) (t : Nat) (e e' : REv) (he : isD t e = false)
    (h : r.rewrite e = some e') : isD t e' = false := by
  rcases mem_rows hr with ⟨k, rr, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩
  · have h' : rwT rr e = some e' := h
    unfold rwT at h'; split at h'
    · split at h' <;> (cases h'; first | rfl | exact he)
    · exact rw_noD rr t e e' he h'
  · cases e with
    | destroy i => simp [regRow] at h; subst h; rfl
    | _ => simp [regRow] at h; subst h; exact he
  · cases e with
    | destroy i => simp [shRow] at h; subst h; rfl
    | _ => simp [shRow] at h; subst h; exact he

/-- once the event is no longer the destruction of t, the step never makes it that destruction again -/
theorem noReturn (g : Game) (pick : List (Rep REv) → REv → Nat) (t : Nat) :
    ∀ (n : Nat) (rs : List (Rep REv)) (e : REv), (∀ r ∈ rs, r ∈ rows g) → isD t e = false →
      (replaceF pick n rs e).1 ≠ some (.destroy t) := by
  intro n
  induction n with
  | zero => intro rs e _ he h; simp only [replaceF, Option.some.injEq] at h; subst h; simp [isD] at he
  | succ n ih =>
    intro rs e hs he
    simp only [replaceF]
    split
    · intro h; simp only [Option.some.injEq] at h; subst h; simp [isD] at he
    · rename_i c cs hc
      have hm : (c :: cs).getD (pick (c :: cs) e) c ∈ rows g :=
        hs _ (mem_cands (show _ ∈ cands _ _ by rw [hc]; exact ReplRules.getD_mem c cs _)).1
      split
      · simp
      · rename_i e' he'
        exact ih _ e' (fun r hr => hs r (List.mem_filter.mp hr).1) (row_noD hm t e e' he he')

/-- the only rows with a regeneration tag 3 * t + 1 are t's regeneration rows -/
theorem tag_reg {g : Game} {r : Rep REv} (hr : r ∈ rows g) (t : Nat) (h : r.tag = 3 * t + 1) :
    r.rewrite (.destroy t) = some (.act t 0) := by
  rcases mem_rows hr with ⟨k, rr, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩
  · simp [rowRep] at h; omega
  · simp [regRow] at h ⊢
  · simp [shRow] at h; omega

theorem tag_sh {g : Game} {r : Rep REv} (hr : r ∈ rows g) (t : Nat) (h : r.tag = 3 * t + 2) :
    r.rewrite (.destroy t) = some (.act t 1) := by
  rcases mem_rows hr with ⟨k, rr, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩
  · simp [rowRep] at h; omega
  · simp [regRow] at h; omega
  · simp [shRow] at h ⊢

/-- a row with tag `tg` whose every same-tag row turns the destruction into something else, applicable and
still offered: the destruction cannot come out unchanged -/
theorem notSame (g : Game) (pick : List (Rep REv) → REv → Nat) (t tg : Nat)
    (htg : ∀ r ∈ rows g, r.tag = tg → ∀ e', r.rewrite (.destroy t) = some e' → isD t e' = false) :
    ∀ (n : Nat) (rs : List (Rep REv)), (∀ r ∈ rs, r ∈ rows g) → rs.length ≤ n →
      (∃ w ∈ rs, w.tag = tg ∧ w.applies (.destroy t) = true) →
      (replaceF pick n rs (.destroy t)).1 ≠ some (.destroy t) := by
  intro n
  induction n with
  | zero => intro rs _ hl ⟨w, hw, _⟩; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at hw; cases hw
  | succ n ih =>
    intro rs hs hl ⟨w, hw, hwt, hwa⟩
    simp only [replaceF]
    split
    · rename_i hc; exact absurd hc (cands_ne ⟨w, hw, hwa⟩)
    · rename_i c cs hc
      generalize hr : (c :: cs).getD (pick (c :: cs) (.destroy t)) c = r
      have hrm : r ∈ rs := hr ▸ (mem_cands (show _ ∈ cands _ _ by rw [hc]; exact ReplRules.getD_mem c cs _)).1
      have hrr : r ∈ rows g := hs r hrm
      split
      · simp
      · rename_i e' he'
        by_cases hd : isD t e' = true
        · have he'd := isD_eq hd; subst he'd
          have hne : r.tag ≠ tg := fun h => by have := htg r hrr h _ he'; simp [isD] at this
          refine ih _ (fun x hx => hs x (List.mem_filter.mp hx).1) ?_ ⟨w, ?_, hwt, hwa⟩
          · have : (rs.filter (·.tag != r.tag)).length < rs.length :=
              List.length_filter_lt_length_iff_exists.mpr ⟨r, hrm, by simp⟩
            omega
          · exact List.mem_filter.mpr ⟨hw, by simp [hwt]; exact fun h => hne h.symm⟩
        · exact noReturn g pick t n _ e' (fun x hx => hs x (List.mem_filter.mp hx).1) (by simpa using hd)

/-- THEOREM (701.19a / 122.1c / 614.8 on the loop): a permanent with a live regeneration shield or a shield
counter: the one step NEVER returns its destruction unchanged (the regeneration or the shield, or another
replacement the affected player chose, applies) -/
theorem replG_destroy (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true)
    (h : regenerationShieldApplies g o = true ∨ o.p.ctrs.contains SB.CK.shield = true) :
    replG g (.destroy o.p.id) ≠ some (.destroy o.p.id) := by
  rw [replG_ordinary _ _ rfl]
  unfold repl replace
  rcases h with h | h
  · obtain ⟨hm, ha, _⟩ := regen_row g o ho hb h
    refine notSame g _ o.p.id (3 * o.p.id + 1) ?_ _ _ (fun _ x => x) (Nat.le_refl _) ⟨_, hm, rfl, ha⟩
    intro r hr htg e' he'; rw [tag_reg hr _ htg] at he'; cases he'; rfl
  · obtain ⟨hm, ha, _⟩ := shield_row g o ho hb h
    refine notSame g _ o.p.id (3 * o.p.id + 2) ?_ _ _ (fun _ x => x) (Nat.le_refl _) ⟨_, hm, rfl, ha⟩
    intro r hr htg e' he'; rw [tag_sh hr _ htg] at he'; cases he'; rfl

theorem findBf_mem {g : Game} {t : Nat} {o : GO} (h : findBf g t = some o) : o ∈ g.objs ∧ o.p.id = t ∧ onBf o = true := by
  unfold findBf at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-- THEOREM (the special path is idle): whenever the loop runs an effect's destroy instruction as written (the
one step returned the destruction unchanged), the permanent has no live regeneration shield and no shield
counter: Gm.destroyZ's own replacement branch is not taken -/
theorem fallback_idle (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hu : replG g (.destroy t) = some (.destroy t)) :
    regenerationShieldApplies g o = false ∧ o.p.ctrs.contains SB.CK.shield = false := by
  obtain ⟨hm, hid, hb⟩ := findBf_mem hf
  subst hid
  by_cases h1 : regenerationShieldApplies g o = true
  · exact absurd hu (replG_destroy g o hm hb (.inl h1))
  by_cases h2 : o.p.ctrs.contains SB.CK.shield = true
  · exact absurd hu (replG_destroy g o hm hb (.inr h2))
  exact ⟨by simpa using h1, by simpa using h2⟩

end CR.ReplIdle

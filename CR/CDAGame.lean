import CR.GameStatic
set_option linter.deprecated false
/-!
# 604.3 / 613.4a characteristic-defining P/T in the game

A characteristic-defining ability ("Nighthowler's power and toughness are each equal to the
number of creature cards in all graveyards") is a static ability (`Sab`) that reads the
current game and produces a layer-7a effect on its own source. 613.4a applies it before
every P/T-setting (7b) and modifying (7c) effect, whatever the timestamps (613.1).
-/
namespace CR.CDAGame
open CR CR.Gm

/-- 604.3: "P/T are each equal to the number of objects satisfying q" (counted in the current game) -/
def cdaCount (q : GO → Bool) : Sab := fun g src =>
  let n : Int := (g.objs.filter q).length
  [(src.p.id, .ptCDA, fun _ => (n, n))]

/-- the CDA only ever affects its own source -/
theorem cdaCount_self (q : GO → Bool) (g : Game) (src : GO) :
    ∀ e ∈ cdaCount q g src, e.1 = src.p.id ∧ e.2.1 = .ptCDA := by
  intro e he; simp [cdaCount] at he; subst he; exact ⟨rfl, rfl⟩

variable {χ : Type}

/-- two effects in different layers are applied lower layer first, given in either order -/
theorem order_two (a b : CEff χ) (h : a.layer.rank < b.layer.rank) (es : List (CEff χ))
    (hes : es = [a, b] ∨ es = [b, a]) : order es = [a, b] := by
  have hp := order_perm es
  have hs := order_sorted es
  have hmA : a ∈ order es := hp.mem_iff.mpr (by rcases hes with rfl | rfl <;> simp)
  have hmB : b ∈ order es := hp.mem_iff.mpr (by rcases hes with rfl | rfl <;> simp)
  have hlen : (order es).length = 2 := by rw [hp.length_eq]; rcases hes with rfl | rfl <;> rfl
  generalize order es = o at hs hmA hmB hlen ⊢
  match o, hlen with
  | [x, y], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA hmB
    simp [List.pairwise_cons] at hs
    have hne : a.layer.rank ≠ b.layer.rank := by omega
    rcases hmA with rfl | rfl <;> rcases hmB with e | e
    · exact absurd (by rw [e]) hne
    · rw [e]
    · subst e; simp [before] at hs; omega
    · exact absurd (by rw [e]) hne

/-- 613.1/613.4: the lower-layer effect applies first, whatever the timestamps or list order -/
theorem two_layers (base : χ) (a b : CEff χ) (h : a.layer.rank < b.layer.rank) :
    chars base [a, b] = b.f (a.f base) ∧ chars base [b, a] = b.f (a.f base) := by
  unfold chars
  rw [order_two a b h [a, b] (Or.inl rfl), order_two a b h [b, a] (Or.inr rfl)]
  exact ⟨rfl, rfl⟩

/-- 613.4a/b: a "becomes x/y" effect (7b) overrides a CDA, even an older one; the CDA value is lost -/
theorem set_beats_cda (base v w : Int × Int) (t1 t2 : Nat) :
    chars base [{ layer := .ptCDA, ts := t1, f := fun _ => v }, { layer := .ptSet, ts := t2, f := fun _ => w }] = w ∧
    chars base [{ layer := .ptSet, ts := t2, f := fun _ => w }, { layer := .ptCDA, ts := t1, f := fun _ => v }] = w := by
  have := two_layers base ({ layer := .ptCDA, ts := t1, f := fun _ => v } : CEff (Int × Int))
    { layer := .ptSet, ts := t2, f := fun _ => w } (by simp [Layer.rank])
  exact this

/-- 613.4a/c: a +x/+y effect (7c) adds to the CDA value, whatever the timestamps -/
theorem mod_adds_to_cda (base v : Int × Int) (x y : Int) (t1 t2 : Nat) :
    chars base [{ layer := .ptMod, ts := t2, f := fun pt => (pt.1 + x, pt.2 + y) }, { layer := .ptCDA, ts := t1, f := fun _ => v }]
      = (v.1 + x, v.2 + y) := by
  have := two_layers base ({ layer := .ptCDA, ts := t1, f := fun _ => v } : CEff (Int × Int))
    { layer := .ptMod, ts := t2, f := fun pt => (pt.1 + x, pt.2 + y) } (by simp [Layer.rank])
  exact this.2

/-- THEOREM (604.3, 613.4a): an object whose only P/T effect is its CDA (n = the current count,
as `cdaCount` computes it) has exactly n/n as its layer-7 P/T, before counters (613.4c) -/
theorem cda_value (n : Int) (base : Nat → Int × Int) (i t : Nat) :
    ptOf base [(i, ({ layer := .ptCDA, ts := t, f := fun _ => (n, n) } : CEff (Int × Int)))] i = (n, n) := by
  simp [ptOf, chars, order]

/-- THEOREM (604.3): a card in any other zone with a counting CDA gets its CDA effect -/
theorem cda_any_zone (sab : Nat → List Sab) (q : GO → Bool) (g : Game) (src : GO)
    (hs : src ∈ g.objs) (hz : onBf src = false) (hq : cdaCount q ∈ abNow sab g src.p) :
    (src.p.id, ({ layer := .ptCDA, ts := src.p.ts, ap := TsApnap.rank g.pls.length g.apl src.p.ctrl, f := fun _ => (((g.objs.filter q).length : Int), ((g.objs.filter q).length : Int)) } : CEff (Int × Int))) ∈ cdaZ sab g := by
  simp only [cdaZ, List.mem_flatMap, List.mem_filter, List.mem_map]
  refine ⟨src, ⟨hs, by simp [hz]⟩, cdaCount q, hq, (src.p.id, Layer.ptCDA, fun _ => (((g.objs.filter q).length : Int), ((g.objs.filter q).length : Int))), ⟨by simp [cdaCount], by simp⟩, rfl⟩

/-- THEOREM (611.3a vs 604.3): off the battlefield the only static effects are CDAs on their own
source -/
theorem cdaZ_only_self (sab : Nat → List Sab) (g : Game) (i : Nat) (e : CEff (Int × Int))
    (h : (i, e) ∈ cdaZ sab g) :
    e.layer = .ptCDA ∧ ∃ src ∈ g.objs, onBf src = false ∧ src.p.id = i := by
  simp only [cdaZ, List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨src, ⟨hs, hb⟩, s, _, x, ⟨_, hx⟩, he⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, e2⟩ := he
  subst e2
  exact ⟨hx.2, src, hs, by simpa using hb, hx.1 ▸ e1⟩

end CR.CDAGame

import CR.TypeLine
import CR.CardName
/-!
# 205.1a instant/sorcery kept, 205.4 supertypes basic/snow/ongoing, 704.5j by 201.2 names (R20, GAPS 309)

R20 hub edits:
* (309a) LayerType.applyT: a "becomes [type]" (set) effect replaces the card types but an object
  with the instant or sorcery card type retains it (205.1a, text checked: "However, an object with
  either the instant or sorcery card type retains that type"). 205.1b ("in addition to its other
  types", "artifact creature", "still a ...") is the add branch, unchanged.
* (309b) SB.Perm.sup: supertype bits basic/snow/ongoing (Sup.*), beside the existing legendary
  and world fields (205.4a). Characteristics: kept by a zone change (400.7) and by layer 4 (205.4b).
* (309c) SB.sameNm (201.2a): the legend rule (SB.dies, 704.5j) compares names with it, so a
  nameless legendary permanent never shares a name with another.
-/
namespace CR.SuperType
open CR CR.Gm CR.SB

/-! ## 205.1a -/

theorem isMask_instant : isMask.testBit CT.instant = true := by decide
theorem isMask_sorcery : isMask.testBit CT.sorcery = true := by decide

/-- 205.1a: an instant keeps the instant card type through a "becomes [type]" effect -/
theorem set_keeps_instant (e : TEff) (cur : TyV) (h : cur.ctype.testBit CT.instant = true) :
    (applyT e cur).ctype.testBit CT.instant = true := by
  unfold applyT; split
  · simp [Nat.testBit_or, Nat.testBit_and, h, isMask_instant]
  · simp [Nat.testBit_or, h]

/-- 205.1a: a sorcery keeps the sorcery card type -/
theorem set_keeps_sorcery (e : TEff) (cur : TyV) (h : cur.ctype.testBit CT.sorcery = true) :
    (applyT e cur).ctype.testBit CT.sorcery = true := by
  unfold applyT; split
  · simp [Nat.testBit_or, Nat.testBit_and, h, isMask_sorcery]
  · simp [Nat.testBit_or, h]

/-- 205.1a: any other card type is replaced: after a setting effect the object has type t
(t not instant/sorcery) exactly when the effect gives it -/
theorem set_replaces (e : TEff) (cur : TyV) (hs : e.set = true) (t : Nat)
    (hi : t ≠ CT.instant) (hso : t ≠ CT.sorcery) :
    (applyT e cur).ctype.testBit t = e.v.ctype.testBit t := by
  have hm : isMask.testBit t = false := by
    simp only [isMask, Nat.testBit_or, Nat.testBit_two_pow, CT.instant, CT.sorcery] at hi hso ⊢
    simp [Ne.symm hi, Ne.symm hso]
  simp [applyT, hs, Nat.testBit_or, Nat.testBit_and, hm]

/-- 205.1a: creature-ness and subtypes come from the setting effect alone -/
theorem set_cre_subs (e : TEff) (cur : TyV) (hs : e.set = true) :
    (applyT e cur).cre = e.v.cre ∧ (applyT e cur).subs = e.v.subs := by
  simp [applyT, hs]

/-- on the real game: a newly created setting effect on an instant spell leaves it an instant -/
theorem addTE_set_instant (base) (g : Game) (o : GO) (c : Nat) (cr : Bool) (sb : List Nat) (e : Bool)
    (h : (tyG base g o).ctype.testBit CT.instant = true) (hR : rowsT g = []) :
    (tyG base (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) o).ctype.testBit CT.instant = true := by
  have shown : blankCommandCard g o = false := by
    cases hd : blankCommandCard g o
    · rfl
    · simp [tyG_base base g o hR, UNow.baseTypeLine, hd] at h
  rw [addTE_set base g o c cr sb e hR shown]; simp [Nat.testBit_or, Nat.testBit_and, h, isMask_instant]

/-! ## 205.4 supertypes -/

def hasSup (p : Perm) (k : Nat) : Bool := p.sup.testBit k

/-- 205.4c: a basic land = a land with the basic supertype (a land with a basic land type but
without the supertype is nonbasic) -/
def basicLand (p : Perm) : Bool := p.ctype.testBit CT.land && hasSup p Sup.basic
/-- 205.4g: a snow permanent; anything else is nonsnow, whatever its name -/
def snowPerm (p : Perm) : Bool := hasSup p Sup.snow

theorem basic_needs_land (p : Perm) (h : basicLand p = true) : p.ctype.testBit CT.land = true := by
  simp only [basicLand, Bool.and_eq_true] at h; exact h.1

theorem basicLand_iff (p : Perm) : basicLand p = true ↔ p.ctype.testBit CT.land = true ∧ p.sup.testBit Sup.basic = true := by
  simp [basicLand, hasSup]

/-- 205.4b: layer 4 (type changes) never changes the supertypes -/
theorem updT_sup (tf ty) (g : Game) (o : GO) : (updT tf ty g o).p.sup = o.p.sup := by
  simp [updT, SubtypeType.clean]

/-- 205.4b on the layer-4 pass over the whole game -/
theorem setTY_sup (tf ty) (g : Game) (o : GO) (h : o ∈ (setTY tf ty g).objs) :
    ∃ x ∈ g.objs, o.p.sup = x.p.sup ∧ o.p.id = x.p.id := by
  simp only [setTY, List.mem_map] at h; obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, updT_sup tf ty g x, by simp [updT, SubtypeType.clean]⟩

/-- 400.7 + 205.4: a zone change keeps the supertypes (a characteristic, not a status) -/
theorem reborn_sup (p : Perm) : p.reborn.sup = p.sup := by simp [Perm.clrF]

/-- 205.4c/g after a type change: a land that becomes another land type keeps being basic or snow
iff it was, so long as it stays a land -/
theorem updT_basic (tf ty) (g : Game) (o : GO) (hl : (updT tf ty g o).p.ctype.testBit CT.land = true) :
    basicLand (updT tf ty g o).p = hasSup o.p Sup.basic := by
  simp [basicLand, hl, hasSup, updT_sup]

/-! ## 704.5j with 201.2a names -/

theorem sameNm_eq_sameName (a b : Nat) : sameNm a b = CardName.sameName a b := rfl

/-- 201.2a/704.5j: a nameless permanent never shares a name -/
theorem sameNm_nameless (b : Nat) : sameNm 0 b = false := rfl

/-- 704.5j: the legend clause of `dies` for a legendary permanent with no name is false, so the
legend rule never puts a nameless legendary permanent into the graveyard -/
theorem legend_nameless (g : G) (o : Perm) (h : o.name = 0) :
    (o.isLegendary && g.bf.any fun o' => o'.isLegendary && sameNmVia g.nameClass o'.name o.name && o'.ctrl == o.ctrl && SB.before g o' o) = false := by
  simp [h, sameNmVia]

/-- 704.5j: with named permanents the clause is the old one (same name code, same controller) -/
theorem legend_named (g : G) (o : Perm) (h : o.name ≠ 0) (plain : g.nameClass = id) :
    (o.isLegendary && g.bf.any fun o' => o'.isLegendary && sameNmVia g.nameClass o'.name o.name && o'.ctrl == o.ctrl && SB.before g o' o) =
    (o.isLegendary && g.bf.any fun o' => o'.isLegendary && o'.name == o.name && o'.ctrl == o.ctrl && SB.before g o' o) := by
  have e : ∀ x : Perm, sameNm x.name o.name = (x.name == o.name) := by
    intro x; unfold sameNm; by_cases hx : x.name = o.name <;> simp [hx, h]
  simp only [plain, sameNmVia_id, e]

end CR.SuperType

import CR.LayerType
import CR.GameToken
/-!
# 205 Type line, on the object data of the game (R19)

Card types are bits of `Perm.ctype` (CT.*), except creature, planeswalker and battle, read from
the fields the rules use for them (`Perm.hasType`); subtypes are `Perm.subs`; of the supertypes
the game state carries legendary (`legend`, 704.5j) and world (`worldTs`, 704.5k). Basic, snow and
ongoing have no field (GAPS 309). Layer 4 (613.1d) is `updT` with the effect list `tyD`.

* 205.2a  hasType reads creature / planeswalker / battle from their fields (hasType_creature, ..)
* 205.2b  an object with several card types meets any criterion naming one of them (any_of_one)
* 205.2c  a token has the card types it was created with (create_types)
* 205.1b  "still a [type]": an adding effect keeps every prior card type and subtype not dropped
          (add_keeps_type, add_keeps_cre, add_keeps_sub)
* 205.1a  a setting effect decides the types (LayerType.set_wins); see GAPS 309 for the
          instant/sorcery exception
* 205.3d  the layer-4 result never keeps a subtype that fits none of the types (SubtypeType.clean,
          LayerType.lay_subsOK)
* 205.4b  supertypes are independent of type changes: layer 4 keeps legendary and world
          (updT_legend, updT_world)
* 400.7   a zone change keeps the type line (reborn_typeline)
-/
namespace CR.TypeLine
open CR CR.Gm CR.SB

theorem hasType_creature (p : Perm) : p.hasType CT.creature = p.isCreature := by
  simp [Perm.hasType, CT.creature]

theorem hasType_pw (p : Perm) : p.hasType CT.planeswalker = p.pw := by
  simp [Perm.hasType, CT.creature, CT.planeswalker]

theorem hasType_battle (p : Perm) : p.hasType CT.battle = (p.siege || p.battleNS) := by
  simp [Perm.hasType, CT.creature, CT.planeswalker, CT.battle]

/-- the other card types are ctype bits -/
theorem hasType_bit (p : Perm) (t : Nat) (h1 : t ≠ CT.creature) (h2 : t ≠ CT.planeswalker) (h3 : t ≠ CT.battle) :
    p.hasType t = p.ctype.testBit t := by
  simp [Perm.hasType, h1, h2, h3]

/-- 205.2b: an object having any one of the card types in a mask satisfies "one of these types" -/
theorem any_of_one (p : Perm) (m t : Nat) (ht : t < 7) (hm : m.testBit t = true) (hp : p.hasType t = true) :
    p.anyType m = true := by
  simp only [Perm.anyType, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨t, ht, hm, hp⟩

/-- 205.2b: an artifact creature is both an artifact and a creature -/
theorem artifact_creature (p : Perm) (ha : p.ctype.testBit CT.artifact = true) (hc : p.isCreature = true) :
    p.hasType CT.artifact = true ∧ p.hasType CT.creature = true := by
  refine ⟨?_, by rw [hasType_creature]; exact hc⟩
  rw [hasType_bit p _ (by decide) (by decide) (by decide)]; exact ha

/-- 205.2c: a token has the card types, subtypes and legendary status it was created with -/
theorem create_types (g : Game) (p : Perm) :
    ∃ o ∈ (create g p).objs, o.token = true ∧ o.p.ctype = p.ctype ∧ o.p.subs = p.subs ∧
      o.p.tyP = p.tyP ∧ o.p.legend = p.legend := by
  refine ⟨_, (create_new g p).2.2, rfl, ?_⟩
  rw [tokE_p]; simp [tokO, Perm.setF]

/-- 205.1b: an effect that adds types ("still a land") keeps every prior card type bit -/
theorem add_keeps_type (e : TEff) (cur : TyV) (hs : e.set = false) (t : Nat) (h : cur.ctype.testBit t = true) :
    (applyT e cur).ctype.testBit t = true := by
  simp [applyT, hs, Nat.testBit_or, h]

theorem add_keeps_cre (e : TEff) (cur : TyV) (hs : e.set = false) (h : cur.cre = true) :
    (applyT e cur).cre = true := by
  simp [applyT, hs, h]

/-- 205.1b: and every prior subtype it does not explicitly remove -/
theorem add_keeps_sub (e : TEff) (cur : TyV) (hs : e.set = false) (st : Nat) (h : st ∈ cur.subs)
    (hd : e.drop st = false) : st ∈ (applyT e cur).subs := by
  simp [applyT, hs, h, hd]

/-- 205.1b: the added types are there too -/
theorem add_gains_type (e : TEff) (cur : TyV) (hs : e.set = false) (t : Nat) (h : e.v.ctype.testBit t = true) :
    (applyT e cur).ctype.testBit t = true := by
  simp [applyT, hs, Nat.testBit_or, h]

/-- 205.4b: layer 4 never changes a supertype -/
theorem updT_legend (tf ty) (g : Game) (o : GO) : (updT tf ty g o).p.legend = o.p.legend := by
  simp [updT, SubtypeType.clean]

theorem updT_world (tf ty) (g : Game) (o : GO) : (updT tf ty g o).p.worldTs = o.p.worldTs := by
  simp [updT, SubtypeType.clean]

/-- 400.7: a new object after a zone change has the same type line (and name) -/
theorem reborn_typeline (p : Perm) :
    p.reborn.ctype = p.ctype ∧ p.reborn.subs = p.subs ∧ p.reborn.tyP = p.tyP ∧
      p.reborn.legend = p.legend ∧ p.reborn.pw = p.pw ∧ p.reborn.siege = p.siege := by
  simp [Perm.reborn, Perm.clrF, Perm.setF, Perm.printed]

end CR.TypeLine

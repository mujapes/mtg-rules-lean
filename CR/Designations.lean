import CR.CardTypes
import CR.GameCopy
/-!
# GAPS 134: designations, one uniform per-object set

Goaded (701.15b), monstrous (701.37b), renowned (702.112b), suspected (701.60b), harnessed
(701.64b), Ring-bearer (701.54b), saddled (702.171b), solved (720.3b), sector (702.158b) are
designations: markers on a permanent that are neither abilities nor copiable values, and that
end when the permanent leaves (400.7). All live in one field `SB.Perm.des : List SB.Desig`.

* 400.7  every zone change in the loop builds the new object with `Perm.reborn`, which clears
         `des`: CardTypes.NewObj now includes `des = []`, so CardTypes.new_object /
         new_act cover every move (resolution, casting, lands, effects, draws, SBA deaths)
* 707.2  copiable values exclude designations: the spell copies of the loop (copyWG, 707.10;
         copySpell) start with none
* designations are a set: designating again does nothing (701.15d, 701.37a, 702.112a, 701.64a)
Player designations (monarch 726, initiative 727, city's blessing 702.131c) are not per-object.
-/
namespace CR.Des
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CardTypes

/-- has designation d -/
def has (p : SB.Perm) (d : SB.Desig) : Bool := p.des.contains d

/-- p becomes d (a set: no effect if it already is) -/
def designate (d : SB.Desig) (p : SB.Perm) : SB.Perm := if has p d then p else { p with des := d :: p.des }

/-- an effect that ends a designation (e.g. 701.60d "no longer suspected") -/
def undesignate (d : SB.Desig) (p : SB.Perm) : SB.Perm := { p with des := p.des.filter (· != d) }

theorem designate_idem (d : SB.Desig) (p : SB.Perm) : designate d (designate d p) = designate d p := by
  unfold designate; split
  · simp_all
  · simp [has]

theorem designate_has (d : SB.Desig) (p : SB.Perm) : has (designate d p) d = true := by
  unfold designate; split
  · assumption
  · simp [has]

theorem undesignate_not (d : SB.Desig) (p : SB.Perm) : has (undesignate d p) d = false := by
  simp [has, undesignate]

/-- designating changes nothing but the designation set -/
theorem designate_only (d : SB.Desig) (p : SB.Perm) : { designate d p with des := p.des } = p := by
  unfold designate; split <;> rfl

/-! ## 400.7: lost on every zone change -/

theorem reborn_des (p : SB.Perm) : p.reborn.des = [] := rfl

theorem reborn_has (p : SB.Perm) (d : SB.Desig) : has p.reborn d = false := by simp [has]

/-- 400.7: the new object loses its previous designations. Room
entry rules can give the new permanent an unlocked designation. -/
theorem zone_change_clears (g : Game) (hv : Valid12 g) (y : GO) (hi : y.p.id = g.fresh) :
    (∀ o z, y ∈ (moveTo g o z).objs → y.p.des = []) ∧
    (∀ t z, y ∈ (moveBf g t z).objs → y.p.des = []) ∧
    (∀ t z, y ∈ (moveStackObj g t z).objs → stripRoomDesignations y.p.des = []) ∧
    (∀ o, y ∈ (toStack g o).objs → y.p.des = []) ∧
    (∀ o, y ∈ (Gm.toBf g o).objs → stripRoomDesignations y.p.des = []) ∧
    (∀ q z, y ∈ (moveFirst q z g).objs → y.p.des = []) ∧
    (∀ ap, y ∈ (drawG ap g).objs → y.p.des = []) := by
  obtain ⟨a, b, c, d, e, f, k⟩ := new_object g hv y hi
  exact ⟨fun o z h => (a o z h).2.2.2.2.2.2.2.2.2.2, fun t z h => (b t z h).2.2.2.2.2.2.2.2.2.2,
    fun t z h => (c t z h).2.2.2.2.2.2.2.2.2.2, fun o h => (d o h).2.2.2.2.2.2.2.2.2.2,
    fun o h => (e o h).2.2.2.2.2.2.2.2.2.2, fun q z h => (f q z h).2.2.2.2.2.2.2.2.2.2,
    fun ap h => (k ap h).2.2.2.2.2.2.2.2.2.2⟩

/-- SBA moves (704.5f-m deaths etc.) -/
theorem sba_move_clears (V : SB.G) (o o' : GO) (h : Gm.act V o = some o') (hz : o'.zone ≠ o.zone) :
    o'.p.des = [] :=
  (new_act V o o' h hz).2.2.2.2.2.2.2.2.2.2

/-! ## 707.2: never copied -/

/-- THEOREM (707.2 + 707.10): the copy of a spell the loop makes (copyWG) has no designations,
whatever the original had -/
theorem copyWG_des (s : WG) (t : Nat) (c : Option Nat) (hv : Valid₁ s.g) (y : GO)
    (hy : y ∈ (copyWG s t c).g.objs) (hi : y.p.id = s.g.fresh) : y.p.des = [] := by
  unfold copyWG at hy
  split at hy
  · exact absurd hi (by have := hv y hy; omega)
  split at hy
  · exact absurd (hi ▸ hv y hy) (Nat.lt_irrefl _)
  · simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact absurd (hi ▸ hv y hy) (Nat.lt_irrefl _)
    · rfl

theorem copySpell_des (w : WG) (sid ctl : Nat) (hv : Valid₁ w.g) (y : GO)
    (hy : y ∈ (copySpell w sid ctl).g.objs) (hi : y.p.id = w.g.fresh) : y.p.des = [] := by
  unfold copySpell at hy; split at hy
  · exact absurd (hi ▸ hv y hy) (Nat.lt_irrefl _)
  · simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact absurd (hi ▸ hv y hy) (Nat.lt_irrefl _)
    · rfl

/-! ## the existing designation actions, on the uniform set -/

/-- 701.37a monstrosity N: if not monstrous, N +1/+1 counters and it becomes monstrous -/
def monstrosity (n : Nat) (p : SB.Perm) : SB.Perm :=
  if has p .monstrous then p else { designate .monstrous p with plus := p.plus + n }

/-- 702.112a renown N (on combat damage to a player): same shape with renowned -/
def renown (n : Nat) (p : SB.Perm) : SB.Perm :=
  if has p .renowned then p else { designate .renowned p with plus := p.plus + n }

theorem monstrosity_once (n m : Nat) (p : SB.Perm) : monstrosity m (monstrosity n p) = monstrosity n p := by
  unfold monstrosity; split
  · simp_all
  · have : has { designate .monstrous p with plus := p.plus + n } .monstrous = true := designate_has _ _
    simp [this]

theorem renown_once (n m : Nat) (p : SB.Perm) : renown m (renown n p) = renown n p := by
  unfold renown; split
  · simp_all
  · have : has { designate .renowned p with plus := p.plus + n } .renowned = true := designate_has _ _
    simp [this]

/-- 701.15b: the players who goaded it -/
def goaders (p : SB.Perm) : List Nat := p.des.filterMap (fun | .goaded q => some q | _ => none)

/-- 701.15d: the same player goading again has no effect -/
theorem goad_again (q : Nat) (p : SB.Perm) :
    designate (.goaded q) (designate (.goaded q) p) = designate (.goaded q) p := designate_idem _ _

theorem goaded_by (q : Nat) (p : SB.Perm) : q ∈ goaders (designate (.goaded q) p) := by
  have h := designate_has (.goaded q) p
  simp only [has, List.contains_iff_mem] at h
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- 701.60c/d, 701.64a, 702.171a: suspect / harness / saddle are `designate`; a new object
(after any zone change) can be suspected again, since it starts with none -/
theorem fresh_object_undesignated (p : SB.Perm) (d : SB.Desig) : has p.reborn d = false := reborn_has p d

end CR.Des

import CR.GameValidStackP7
/-!
# GAP 25 (113.12): ability grant vs quality — syntactic criterion from rulings
Ruling (Ruxa / Muraganda class): "Auras and Equipment that grant abilities use the words
'gains' or 'has' and list a keyword ability or an ability in quotation marks."
"No abilities" = no rules text, incl. abilities that work in other zones (cycling counts).
General rule: an effect clause grants iff (verb ∈ {gains, has}) ∧ (object is keyword ∨ quoted).
-/
namespace CR.GrantForm

inductive Verb | gains | has | other
inductive Obj | keyword | quoted | phrase   -- phrase: "can't be blocked", "+1/+1", ...

structure Clause where
  verb : Verb
  obj  : Obj

def grants : Clause → Bool
  | ⟨.gains, .keyword⟩ | ⟨.gains, .quoted⟩ | ⟨.has, .keyword⟩ | ⟨.has, .quoted⟩ => true
  | _ => false

/-- a creature has abilities iff its own text is nonempty or some applied clause grants -/
def hasAbilities (ownText : Nat) (applied : List Clause) : Bool :=
  ownText != 0 || applied.any grants

theorem phrase_is_quality (v : Verb) : grants ⟨v, .phrase⟩ = false := by cases v <;> rfl
theorem other_verb (o : Obj) : grants ⟨.other, o⟩ = false := by cases o <;> rfl
/-- "can't be blocked" from an Equipment keeps a vanilla creature ability-less -/
theorem vanilla_stays (v : Verb) : hasAbilities 0 [⟨v, .phrase⟩] = false := by
  cases v <;> rfl
theorem flying_counts : hasAbilities 0 [⟨.gains, .keyword⟩] = true := rfl

open CR.Gm CR.GameValid CR.GameValidStack

/-- Apply a blocking restriction without granting a keyword or other ability. -/
def cannotBeBlocked (attacker : Nat) (untilCleanup : Bool) : EffI :=
  .book (fun g =>
    let row := if untilCleanup then [(attacker : Int), (g.cleanups : Int)] else [(attacker : Int)]
    { g with ext := fun tag => if tag = unblockableQualityTag then row :: g.ext tag else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem cannotBeBlocked_quality (g : Game) (attacker : Nat) (untilCleanup : Bool) :
    let after := (cannotBeBlocked attacker untilCleanup).run g
    after.objs = g.objs ∧ after.kweffs = g.kweffs ∧
      after.ext lsTag = g.ext lsTag ∧ unblockedByQuality after attacker = true := by
  cases untilCleanup <;> simp [cannotBeBlocked, EffI.run, unblockedByQuality, unblockableQualityTag, lsTag]

/-- A type-setting effect records the characteristic change without
adding anything to the printed objects or the keyword effect store. -/
theorem settingTypes_is_not_grant (g : Game) (id types : Nat) (creature : Bool)
    (subtypes : List Nat) (untilCleanup : Bool)
    (active : phasedEffectTarget g id = false) :
    let after := (EffI.typeC id true types creature subtypes untilCleanup).run g
    after.teffs = g.teffs ++ [(id, true, types, creature, subtypes, untilCleanup, fun _ => false)] ∧
      after.objs = g.objs ∧ after.kweffs = g.kweffs ∧ after.ext lsTag = g.ext lsTag := by
  simp [EffI.run, active]

theorem quality_refuses_block (g : Game) (a b : Nat) (ao bo : GO)
    (ha : objById g a = some ao) (hb : objById g b = some bo)
    (h : unblockedByQuality g a = true) : evPass g b a = false := by
  simp [evPass, ha, hb, h]

theorem quality_decl_refused (s : CC) (pairs : List (Nat × Nat)) (a b : Nat) (ao bo : GO)
    (ha : objById s.c.ps.s.g a = some ao) (hb : objById s.c.ps.s.g b = some bo)
    (h : unblockedByQuality s.c.ps.s.g a = true) : (b, a) ∉ blkDecl s pairs := by
  intro proposed
  unfold blkDecl menaceKeep at proposed
  have accepted := (List.mem_filter.mp (List.mem_filter.mp proposed).1).2
  simp only [Bool.and_eq_true, quality_refuses_block _ _ _ ao bo ha hb h, Bool.false_eq_true] at accepted
  exact accepted.2

end CR.GrantForm

import CR.GameEff
import CR.GameSpell
import CR.GameCast
/-!
# Targets on the combined game (601.2c, 608.2b)

* 601.2c targets are chosen as the spell is cast; an illegal choice makes the cast illegal
         (727: the game returns to before the cast)
* 608.2b on resolution, if every target is now illegal, the spell doesn't resolve: none
         of its instructions happen; it is put into its owner's graveyard
Legality here = "a battlefield object with that id exists" (more conditions, e.g.
"target creature", plug in as card data `legalT`).
`WG` keeps, per stack object, its chosen target in `tg`.
-/
namespace CR.Gm
open CR

structure TgS where
  c  : CS
  tg : List (Nat × Nat) := []      -- (stack object id, target id)

def castT (cost : Nat → Cost) (sorc : Nat → Bool) (legalT : Game → Nat → Bool) (m : Bool)
    (t : TgS) (pl i tgt : Nat) : TgS :=
  if !legalT t.c.ps.s.g tgt then t else
  let c' := cast cost sorc m t.c pl i
  if c'.ps.s.stack.length = t.c.ps.s.stack.length then t   -- cast did not happen
  else { c := c', tg := (t.c.ps.s.g.fresh, tgt) :: t.tg }

def tgtOf (t : TgS) (sid : Nat) : Option Nat := (t.tg.find? (·.1 == sid)).map (·.2)

/-- resolve a spell's effect with its recorded target, or fizzle (608.2b). -/
def resolveT (perm : Nat → Bool) (legalT : Game → Nat → Bool) (text : Nat → Nat → List Prim)
    (sid : Nat) (g : Game) (tg : Option Nat) (ent : Game → Nat → Nat → Game → Game := fun _ _ _ g => g) : Game :=
  match findStack g sid with
  | none => g
  | some o => match tg with
    | none => finishSpell perm (runPrims sid g (text o.p.name sid)) sid ent
    | some t =>
      if legalT g t then finishSpell perm (runPrims sid g (text o.p.name t)) sid ent
      else moveTo g o .graveyard      -- fizzle: no instructions, to graveyard

/-! ## Theorems (all states) -/

/-- 601.2c/727: an illegal target choice changes nothing. -/
theorem castT_illegal (cost sorc legalT m) (t : TgS) (pl i tgt : Nat) (h : legalT t.c.ps.s.g tgt = false) :
    castT cost sorc legalT m t pl i tgt = t := by
  unfold castT; simp [h]

/-- 608.2b: a spell whose target became illegal does nothing and goes to the graveyard
(even a permanent spell — targeting permanent spells are Auras, 303.4, which also go). -/
theorem fizzle (perm legalT text) (sid : Nat) (g : Game) (o : GO) (t : Nat)
    (hf : findStack g sid = some o) (hl : legalT g t = false) :
    resolveT perm legalT text sid g (some t) = moveTo g o .graveyard := by
  unfold resolveT; rw [hf]; simp [hl]

/-- a fizzled spell changes no object other than moving itself: everything else is kept. -/
theorem fizzle_others (perm legalT text) (sid : Nat) (g : Game) (o : GO) (t : Nat)
    (hf : findStack g sid = some o) (hl : legalT g t = false) :
    ∀ x ∈ g.objs, x.p.id ≠ o.p.id → x ∈ (resolveT perm legalT text sid g (some t)).objs := by
  intro x hx hne; rw [fizzle perm legalT text sid g o t hf hl]
  simp only [moveTo, List.mem_append, List.mem_filter]
  exact Or.inl ⟨hx, by simpa using hne⟩

end CR.Gm

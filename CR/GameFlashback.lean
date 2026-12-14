import CR.GameCast
/-!
# 702.34 flashback: cast from the graveyard; exiled instead of moving anywhere else

* 702.34a "you may cast this card from your graveyard if the resulting spell is cast with
          flashback (paying its flashback cost)"; and "if the flashback cost was paid,
          exile this card instead of putting it anywhere else any time it would leave the stack"
* the replacement is a destination rewrite on stack exits (like 903.9b), idempotent
-/
namespace CR.Gm
open CR

def findGy (g : Game) (pl i : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == i && o.zone == .graveyard && holderOf o == pl

/-- graveyard -> stack as a new object, zone event (400.7) -/
def gyToStack (g : Game) (o : GO) : Game :=
  { g with objs := g.objs.filter (fun x => x.p.id != o.p.id) ++
                   [{ o with zone := .stack, p := ({ o.p with id := g.fresh, ctrl := holderOf o }).reborn }],
           fresh := g.fresh + 1,
           evs := g.evs ++ [.zone o.p.id g.fresh .graveyard .stack] }

structure FS' where
  c  : CS
  fb : List Nat := []        -- stack object ids cast with flashback

def castFb (fbCost : Nat → Option Cost) (sorc : Nat → Bool) (m : Bool) (x : FS') (pl i : Nat) : FS' :=
  if seatAllowed x.c.ps.s.g x.c.ps.holder pl = false then x else
  match findGy x.c.ps.s.g pl i with
  | none => x
  | some o =>
    match fbCost o.p.name with
    | none => x                                        -- no flashback: can't cast from graveyard
    | some k =>
      if !mayCast (sorc o.p.name) m (seatAllowed x.c.ps.s.g x.c.ps.active pl) x.c.ps.s.stack.isEmpty then x else
      match payS x.c pl k with
      | none => x
      | some p' =>
        let s0 := x.c.ps.s
        let s1 : WG := { s0 with g := gyToStack s0.g o, stack := (s0.g.fresh, 0) :: s0.stack }
        { c := { ps := { x.c.ps with s := s1, passes := 0 }, pools := x.c.pools.set pl p', snow := snowAfter x.c pl k.snowS },
          fb := s0.g.fresh :: x.fb }

/-- 702.34a replacement: a flashback spell leaving the stack goes to exile instead -/
def fbDest (isFb : Bool) (to : Zone) : Zone := if isFb && to != .stack then .exile else to

/-! ## Theorems -/

/-- a card without flashback can never be cast from the graveyard this way -/
theorem fb_needs_keyword (fbCost sorc m) (x : FS') (pl i : Nat) (o : GO) (hf : findGy x.c.ps.s.g pl i = some o)
    (hn : fbCost o.p.name = none) : castFb fbCost sorc m x pl i = x := by
  unfold castFb; split
  · rfl
  · rw [hf]; simp only [hn]

theorem fb_needs_priority (fbCost sorc m) (x : FS') (pl i : Nat) (h : seatAllowed x.c.ps.s.g x.c.ps.holder pl = false) :
    castFb fbCost sorc m x pl i = x := by unfold castFb; rw [if_pos h]

/-- 702.34a: wherever it would go from the stack (graveyard on resolve, countered, ...), it is exiled -/
theorem fb_exiled (to : Zone) (h : to ≠ .stack) : fbDest true to = .exile := by
  simp [fbDest, h]

theorem fbDest_idem (b : Bool) (to : Zone) : fbDest b (fbDest b to) = fbDest b to := by
  unfold fbDest; cases b <;> cases to <;> rfl

theorem fbDest_plain (to : Zone) : fbDest false to = to := by simp [fbDest]

end CR.Gm

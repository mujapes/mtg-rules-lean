import CR.Casting
import CR.GamePass
/-!
# Casting a spell on the combined game (601.2, 117.1a, 117.3c, 307.1, 727)

* 117.1a/601.2 only the player with priority casts; 307.1 sorcery timing (Casting.mayCast)
* 601.2a the card moves from hand to the stack — a NEW object (400.7) with a zone event
* 601.2f-h total cost paid from the caster's pool (Casting.pay; conserves mana)
* 117.3c the caster keeps priority;   727 an illegal/unpayable cast leaves the game unchanged
Card data: `cost : Nat → Cost` and `sorc : Nat → Bool` by card (name) id.
-/
namespace CR.Gm
open CR

structure CS where
  ps    : PS
  pools : List Mana              -- per seat

def findHand (g : Game) (pl i : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == i && o.zone == .hand && holderOf o == pl

/-- hand -> stack as a new object (400.7), emitting the zone event. -/
def toStack (g : Game) (o : GO) : Game :=
  { g with objs := g.objs.filter (fun x => x.p.id != o.p.id) ++
                   [{ o with zone := .stack, p := ({ o.p with id := g.fresh, ctrl := holderOf o }).reborn }],
           fresh := g.fresh + 1,
           evs := g.evs ++ [.zone o.p.id g.fresh .hand .stack] }

def cast (cost : Nat → Cost) (sorc : Nat → Bool) (mainPhase : Bool) (c : CS) (pl i : Nat) : CS :=
  if c.ps.holder ≠ pl then c else
  match findHand c.ps.s.g pl i with
  | none => c
  | some o =>
    if !mayCast (sorc o.p.name) mainPhase (pl == c.ps.active) c.ps.s.stack.isEmpty then c else
    match pay (c.pools.getD pl {}) (cost o.p.name) with
    | none => c
    | some p' =>
      let g' := toStack c.ps.s.g o
      { ps := { c.ps with s := { c.ps.s with g := g', stack := (c.ps.s.g.fresh, 0) :: c.ps.s.stack },
                           passes := 0 },
        pools := c.pools.set pl p' }

/-! ## Theorems (all states, all cards) -/

/-- 117.1a: only the priority holder can change the game by casting. -/
theorem cast_needs_priority (cost sorc m) (c : CS) (pl i : Nat) (h : c.ps.holder ≠ pl) :
    cast cost sorc m c pl i = c := by unfold cast; rw [if_pos h]

/-- 727: an unpayable cast changes nothing. -/
theorem cast_unpaid (cost sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o) (hp : pay (c.pools.getD pl {}) (cost o.p.name) = none) :
    cast cost sorc m c pl i = c := by
  unfold cast; split
  · rfl
  · rw [hf]; simp only; split
    · rfl
    · rw [hp]

/-- 307.1: a sorcery-speed spell can't be cast with a non-empty stack. -/
theorem cast_sorcery_stack (cost sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o) (hs : sorc o.p.name = true) (hne : c.ps.s.stack ≠ []) :
    cast cost sorc m c pl i = c := by
  unfold cast; split
  · rfl
  · rw [hf]; simp only
    have : c.ps.s.stack.isEmpty = false := by cases h : c.ps.s.stack <;> simp_all
    rw [if_pos (by simp [mayCast, hs, this])]

/-- success: the new stack object is on top, the caster keeps priority (117.3c), the
pool paid exactly the cost (601.2h), and a hand->stack zone event names the new id. -/
theorem cast_ok (cost sorc m) (c : CS) (pl i : Nat) (o : GO) (p' : Mana)
    (hh : c.ps.holder = pl) (hf : findHand c.ps.s.g pl i = some o)
    (ht : mayCast (sorc o.p.name) m (pl == c.ps.active) c.ps.s.stack.isEmpty = true)
    (hp : pay (c.pools.getD pl {}) (cost o.p.name) = some p') :
    let c' := cast cost sorc m c pl i
    c'.ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack ∧ c'.ps.holder = pl ∧
    p'.total + (cost o.p.name).colored.total + (cost o.p.name).generic = (c.pools.getD pl {}).total ∧
    Event.zone o.p.id c.ps.s.g.fresh .hand .stack ∈ c'.ps.s.g.evs := by
  simp only
  unfold cast; rw [if_neg (by simp [hh]), hf]; simp only
  rw [if_neg (by simp [ht]), hp]; simp only
  refine ⟨trivial, hh, pay_conserves _ _ _ hp, ?_⟩
  simp [toStack]

end CR.Gm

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

/-- 608.2g/601.3: an effect lets pl cast object i now (Game.fcast) -/
def freeFor (g : Game) (pl i : Nat) : Bool := g.fcast.any (fun f => f.1 == pl && f.2.1 == i)

/-- the object an fcast permission names, if it is in a zone a spell can be cast from (not the
stack, not the battlefield) -/
def findFree (g : Game) (pl i : Nat) : Option GO :=
  if freeFor g pl i then g.objs.find? (fun o => o.p.id == i && o.zone != .stack && o.zone != .battlefield) else none

/-- 601.3: what pl may begin to cast: a card in their hand, or an object an effect lets them cast now -/
def findCast (g : Game) (pl i : Nat) : Option GO :=
  match findHand g pl i with
  | some o => some o
  | none => findFree g pl i

/-- 601.2a: the card moves from its zone to the stack as a new object (400.7), emitting the
zone event; a used free-cast permission for it is gone -/
def toStack (g : Game) (o : GO) : Game :=
  { g with objs := g.objs.filter (fun x => x.p.id != o.p.id) ++
                   [{ o with zone := .stack, p := ({ o.p with id := g.fresh, ctrl := holderOf o }).reborn }],
           fresh := g.fresh + 1,
           evs := g.evs ++ [.zone o.p.id g.fresh o.zone .stack],
           fcast := g.fcast.filter (fun f => f.2.1 != o.p.id) }

/-- 601.2: priority and timing (117.1a, 307.1) apply unless an effect lets pl cast it now
(608.2g: during a resolution, timing permissions are ignored) -/
def cast (cost : Nat → Cost) (sorc : Nat → Bool) (mainPhase : Bool) (c : CS) (pl i : Nat) : CS :=
  if c.ps.holder ≠ pl ∧ freeFor c.ps.s.g pl i = false then c else
  match findCast c.ps.s.g pl i with
  | none => c
  | some o =>
    if freeFor c.ps.s.g pl i = false ∧ mayCast (sorc o.p.name) mainPhase (pl == c.ps.active) c.ps.s.stack.isEmpty = false then c else
    match pay (c.pools.getD pl {}) (cost o.p.name) with
    | none => c
    | some p' =>
      let g' := toStack c.ps.s.g o
      { ps := { c.ps with s := { c.ps.s with g := g', stack := (c.ps.s.g.fresh, 0) :: c.ps.s.stack },
                           passes := 0 },
        pools := c.pools.set pl p' }

theorem findCast_spec (g : Game) (pl i : Nat) (o : GO) (h : findCast g pl i = some o) :
    o ∈ g.objs ∧ o.p.id = i ∧ o.zone ≠ .stack ∧ o.zone ≠ .battlefield := by
  unfold findCast at h; split at h
  · rename_i ho; cases h
    have := List.mem_of_find?_eq_some ho; have hp := List.find?_some ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨this, hp.1.1, by rw [hp.1.2]; simp, by rw [hp.1.2]; simp⟩
  · unfold findFree at h; split at h
    · have := List.mem_of_find?_eq_some h; have hp := List.find?_some h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
      exact ⟨this, hp.1.1, hp.1.2, hp.2⟩
    · cases h

theorem findCast_of_hand (g : Game) (pl i : Nat) (o : GO) (h : findHand g pl i = some o) : findCast g pl i = some o := by
  unfold findCast; rw [h]

/-- without a free permission, casting finds exactly the hand card -/
theorem findCast_hand (g : Game) (pl i : Nat) (h : g.fcast = []) : findCast g pl i = findHand g pl i := by
  unfold findCast findFree freeFor; rw [h]; cases findHand g pl i <;> rfl

/-! ## Theorems (all states, all cards) -/

/-- 117.1a: only the priority holder can change the game by casting. -/
theorem cast_needs_priority (cost sorc m) (c : CS) (pl i : Nat) (h : c.ps.holder ≠ pl) (hf : freeFor c.ps.s.g pl i = false) :
    cast cost sorc m c pl i = c := by unfold cast; rw [if_pos ⟨h, hf⟩]

/-- 727: an unpayable cast changes nothing. -/
theorem cast_unpaid (cost sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o) (hp : pay (c.pools.getD pl {}) (cost o.p.name) = none) :
    cast cost sorc m c pl i = c := by
  unfold cast; split
  · rfl
  · rw [findCast_of_hand _ _ _ _ hf]; simp only; split
    · rfl
    · rw [hp]

/-- 307.1: a sorcery-speed spell can't be cast with a non-empty stack. -/
theorem cast_sorcery_stack (cost sorc m) (c : CS) (pl i : Nat) (o : GO)
    (hf : findHand c.ps.s.g pl i = some o) (hs : sorc o.p.name = true) (hne : c.ps.s.stack ≠ [])
    (hfr : freeFor c.ps.s.g pl i = false) :
    cast cost sorc m c pl i = c := by
  unfold cast; split
  · rfl
  · rw [findCast_of_hand _ _ _ _ hf]; simp only
    have : c.ps.s.stack.isEmpty = false := by cases h : c.ps.s.stack <;> simp_all
    rw [if_pos ⟨hfr, by simp [mayCast, hs, this]⟩]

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
  have hz : o.zone = .hand := by
    have hp := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1.2
  unfold cast; rw [if_neg (by simp [hh]), findCast_of_hand _ _ _ _ hf]; simp only
  rw [if_neg (by simp [ht]), hp]; simp only
  refine ⟨trivial, hh, pay_conserves _ _ _ hp, ?_⟩
  simp [toStack, hz]

end CR.Gm

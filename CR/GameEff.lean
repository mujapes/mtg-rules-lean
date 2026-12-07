import CR.Game
/-!
# Effect primitives on the combined game (card-independent; cards are data over these)

* 120.3c/e/h damage: marked on a creature, removes loyalty from a planeswalker and defense from a battle (event dmgObj); 120.3a to a player =
         life loss; 120.8 zero damage is no event
* 122.1  put / remove counters (plus-one, minus-one) — event ctr
* 119.3  gain / lose life — event lifeChg (0 = no event, 119.9)
* 608.2c instructions are followed in the order written; 608.2b an instruction whose
         object is gone does nothing (101.3)
A spell's effect = list of primitives, run before finishSpell (608.2n/608.3).
-/
namespace CR.Gm

inductive Prim where
  | dmg (tgt n : Nat)          -- object id
  | dmgPl (pl n : Nat) (cmb : Bool := false)   -- cmb: combat damage (510.2)
  | plus (tgt n : Nat) | minus (tgt n : Nat)
  | life (pl : Nat) (d : Int)
  | poison (pl n : Nat)          -- 122.1/104.3d: pl gets n poison counters (702.70 poisonous, 702.164 toxic, 702.90 infect)
deriving Repr

def onObj (g : Game) (i : Nat) (f : GO → GO) : Game :=
  { g with objs := g.objs.map fun o => if o.p.id == i && o.zone == .battlefield then f o else o }

/-- 120.3c/e/h: damage to a permanent. A planeswalker loses that many loyalty counters and a
Siege battle that many defense counters; damage is marked on everything else, and on a
planeswalker that is also a creature (`creatureOrBattle`) -/
def hurt (n : Nat) (p : SB.Perm) : SB.Perm :=
  { p with damage := if (p.pw || p.siege) && !(p.pw && p.creatureOrBattle) then p.damage else p.damage + n,
           loyalty := if p.pw then p.loyalty - n else p.loyalty,
           defense := if p.siege then p.defense - n else p.defense }

@[simp] theorem hurt_id (n : Nat) (p : SB.Perm) : (hurt n p).id = p.id := rfl

theorem hurt_comm (n m : Nat) (p : SB.Perm) : hurt m (hurt n p) = hurt n (hurt m p) := by
  unfold hurt
  cases hp : p.pw <;> cases hs : p.siege <;> cases hc : p.creatureOrBattle <;> simp <;> omega


def present (g : Game) (i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.zone == .battlefield

def setLife (g : Game) (pl : Nat) (d : Int) : Game :=
  { g with pls := g.pls.modify pl fun p => { p with life := p.life + d } }

def prim (src : Nat) (g : Game) : Prim → Game
  | .dmg t n => if n = 0 ∨ !present g t then g else
      { onObj g t (fun o => { o with p := hurt n o.p }) with
        evs := g.evs ++ [.dmgObj src t n] }
  | .dmgPl pl n cmb => if n = 0 then g else { setLife g pl (-(n : Int)) with evs := g.evs ++ [.dmgPl src pl n cmb, .lifeChg pl (-(n : Int))] }
  | .plus t n => if n = 0 ∨ !present g t then g else
      { onObj g t (fun o => { o with p := { o.p with plus := o.p.plus + n } }) with evs := g.evs ++ [.ctr t n] }
  | .minus t n => if n = 0 ∨ !present g t then g else
      { onObj g t (fun o => { o with p := { o.p with minus := o.p.minus + n } }) with evs := g.evs ++ [.ctr t (-(n : Int))] }
  | .life pl d => if d = 0 then g else { setLife g pl d with evs := g.evs ++ [.lifeChg pl d] }
  | .poison pl n => { g with pls := g.pls.modify pl fun p => { p with poison := p.poison + n } }

/-- 608.2c: in order. -/
def runPrims (src : Nat) (g : Game) (ps : List Prim) : Game := ps.foldl (prim src) g

/-! ## Theorems (all states) -/

/-- 608.2b/101.3: an instruction on an object that is gone changes nothing. -/
theorem gone_noop (src : Nat) (g : Game) (t n : Nat) (h : present g t = false) :
    prim src g (.dmg t n) = g ∧ prim src g (.plus t n) = g ∧ prim src g (.minus t n) = g := by
  simp [prim, h]

/-- 120.8 / 119.9: zero amounts are not events and change nothing. -/
theorem zero_noop (src : Nat) (g : Game) (t pl : Nat) :
    prim src g (.dmg t 0) = g ∧ prim src g (.dmgPl pl 0) = g ∧ prim src g (.life pl 0) = g := by
  simp [prim]

theorem onObj_ids (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) :
    (onObj g i f).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold onObj; rw [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split
  · rw [(hf o).1, (hf o).2]
  · rfl

/-- effects never create, destroy or move objects (only SBAs/moves do): ids and zones kept. -/
theorem prim_keeps_ids (src : Nat) (g : Game) (q : Prim) :
    (prim src g q).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (prim src g q).fresh = g.fresh := by
  cases q <;> simp only [prim] <;> (try split) <;> (try exact ⟨rfl, rfl⟩) <;>
    first
    | exact ⟨onObj_ids _ _ _ (fun _ => ⟨rfl, rfl⟩), rfl⟩
    | exact ⟨rfl, rfl⟩
    | simp

theorem runPrims_keeps_ids (src : Nat) (ps : List Prim) : ∀ g : Game,
    (runPrims src g ps).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (runPrims src g ps).fresh = g.fresh := by
  induction ps with
  | nil => intro g; exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    intro g; simp only [runPrims, List.foldl_cons]
    have h1 := prim_keeps_ids src g q
    have h2 := ih (prim src g q)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end CR.Gm

import Core

/-! New Core work goes here (Core.lean frozen as Core.olean; rebuild with check.sh). -/

/-! Protection from a color (702.16b-e), with colors in a side table (Core.olean is frozen).
`col id` = color of object id, `prot id` = colors it has protection from. -/

structure Colors where
  col : Nat → Nat
  prot : Nat → List Nat

def protects (c : Colors) (p src : Nat) : Bool := (c.prot p).contains (c.col src)

-- B: a protected attacker can't be blocked by creatures of that color (702.16f)
def legalBlocksP (c : Colors) (g : Game) (blocks : List (Nat × Nat)) : List (Nat × Nat) :=
  legalBlocks g (blocks.filter fun (b, a) => !protects c a b)

-- T: can't be the target of spells of that color (702.16c)
def canCastP (c : Colors) (g : Game) (who : Nat) (main : Bool) (id : Nat) : Bool :=
  canCast g who main id && (find g id).any fun o =>
    match o.target with | some t => !protects c t id | none => true

-- D: damage from a source of that color is prevented (702.16e)
def dealAllP (c : Colors) (g : Game) (evs : List (Nat × Nat × Nat)) : Game :=
  dealAll g (evs.filter fun (s, t, _) => !protects c t s)

def gPro : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2 },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3, controller := 2 },
             { id := 3, zone := .hand, target := some 1, burn := 3, controller := 2 }],
    life := 20 }

-- object 1 has protection from red (2); 2 and 3 are red
def cPro : Colors := { col := fun i => if i == 2 || i == 3 then 2 else 0, prot := fun i => if i == 1 then [2] else [] }

theorem protection_bdt :
    legalBlocksP cPro gPro [(2, 1)] = [] ∧
    canCastP cPro gPro 2 false 3 = false ∧
    (sbaLoop (dealAllP cPro gPro [(3, 1, 3)]) 4).objs.map (·.zone) = [.battlefield, .battlefield, .hand] := by
  decide

/-! D in combat: the same damage step as Core's dmgStepC (default split), with each damage
event from a protected-against source prevented (702.16e). Lifelink gains only count
damage actually dealt to the player. -/

def dmgStepP (c : Colors) (g : Game) (ok : List Nat) (blocks : List (Nat × Nat))
    (who : Nat → Bool) : Game :=
  let parts := ok.map fun a =>
    let all := (blocks.filter (·.2 == a)).map (·.1)
    let bs := all.filter (alive g)
    let back := (bs.filter who).map fun b => (b, a, pw g b)
    if !(who a && alive g a) then (back, 0)
    else if all.isEmpty then (back, pw g a)
    else let (e, l) := assignBlocked g a bs; (e ++ back, l)
  let toPlayer := parts.foldl (fun (s : Nat) p => s + p.2) 0
  let llGain := (ok.zip parts).foldl (fun (s : Nat) (a, p) =>
    if (find g a).any (·.lifelink) then s + p.2 else s) 0
  let d := dealAllP c g (parts.flatMap (·.1))
  sbaLoop { d with life := d.life + llGain, life2 := d.life2 - toPlayer } 8

def combatPro (c : Colors) (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let blocks := (legalBlocksP c g1 blocks).filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let isC := fun i => (find g1 i).any (·.creature)   -- 506.4
  let ok := ok.filter isC
  let blocks := blocks.filter fun b => isC b.1 && isC b.2
  let g2 := dmgStepP c g1 ok blocks (fun i => fs g1 i || ds g1 i)
  dmgStepP c g2 ok blocks (fun i => !fs g1 i || ds g1 i)

-- pro-red 2/2 blocks the red 3/3: takes no damage, deals 2
def gProBlk : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2, controller := 2 },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3 }],
    life := 20 }

theorem protection_combat :
    (combatPro cPro gProBlk [2] [(1, 2)]).objs.map (fun o => (o.zone, o.damage)) =
      [(.battlefield, 0), (.battlefield, 2)] := by decide

/-! Safety, for all games and declarations (not fixtures). -/

/-- every surviving block obeys flying/reach (702.9b) -/
theorem legalBlocks_sound (g : Game) (blocks : List (Nat × Nat)) :
    ∀ p ∈ legalBlocks g blocks, canBlock g p.1 p.2 = true := by
  intro p hp
  unfold legalBlocks at hp
  simp only [List.mem_filter] at hp
  exact hp.1.2

/-- a menace attacker that keeps any block keeps at least two (702.111b) -/
theorem legalBlocks_menace (g : Game) (blocks : List (Nat × Nat)) (a : Nat)
    (hm : (find g a).any (·.menace) = true) (hne : ((legalBlocks g blocks).filter (·.2 == a)) ≠ []) :
    ((legalBlocks g blocks).filter (·.2 == a)).length ≥ 2 := by
  unfold legalBlocks at *
  generalize hbs : (capBlocks g (blocks.filter (fun (b, a) => canBlock g b a))).filter (fun (b, a) => canBlock g b a) = bs at *
  rw [List.filter_filter] at *
  by_cases h2 : (bs.filter (·.2 == a)).length ≥ 2
  · have : (bs.filter fun x => (x.2 == a) && (!((find g x.2).any (·.menace)) || (bs.filter (·.2 == x.2)).length ≥ 2))
        = bs.filter (·.2 == a) := by
      apply List.filter_congr; intro x _
      by_cases hx : x.2 = a
      · subst hx; simp [h2]
      · simp [hx]
    rw [this]; exact h2
  · exfalso; apply hne
    rw [List.filter_eq_nil_iff]; intro x _
    by_cases hx : x.2 = a
    · subst hx; simp [hm, h2]
    · simp [hx]

/-- hexproof (702.11b), for all games: if spell `id` targets `t`, and `t` has hexproof and
is controlled by someone other than the caster, the cast is illegal. -/
theorem hexproof_never_targeted (g : Game) (who id t : Nat) (main : Bool) (o x : Obj)
    (ho : find g id = some o) (ht : o.target = some t) (hx : find g t = some x)
    (hh : x.hexproof = true) (hc : x.controller ≠ who) :
    canCast g who main id = false := by
  unfold canCast
  simp only [ho, Option.any_some, ht, hx, hh, Bool.true_and]
  simp [hc]

/-! Hexproof also stops opponents' abilities (702.11b): activation with an illegal target
is refused (602.2b, 601.2c). -/

def activateH (g : Game) (src tgt : Nat) : Game :=
  match find g src, find g tgt with
  | some s, some x => if x.hexproof && x.controller != s.controller then g else activate g src tgt
  | _, _ => g

theorem activateH_hexproof (g : Game) (src tgt : Nat) (s x : Obj)
    (hs : find g src = some s) (hx : find g tgt = some x)
    (hh : x.hexproof = true) (hc : x.controller ≠ s.controller) : activateH g src tgt = g := by
  unfold activateH; simp [hs, hx, hh, hc]

def gPingH : Game := { gPing with objs := gPing.objs.map fun o =>
  if o.id == 2 then { o with hexproof := true, controller := 2 } else o }

theorem ping_hexproof : (activateH gPingH 1 2).stack = [] ∧ (activateH gPing 1 2).stack ≠ [] := by decide

/-- 704.5g, for any object: a battlefield creature with damage ≥ toughness > 0 and no
persist, no regeneration shield (701.19) and not indestructible (702.12b) is in the graveyard
after one SBA pass. -/
theorem sba_lethal (o : Obj) (hz : o.zone = .battlefield) (hc : o.creature = true)
    (hl : (o.damage : Int) ≥ tough o) (hp : o.persist = false) (hi : o.indestructible = false)
    (hr : o.regen = 0) :
    (sbaObj o).zone = .graveyard := by
  have hd : dies o = true := by unfold dies; simp [hz, hc, hl, hi]
  unfold sbaObj; simp [hd, hp, hr]

/-- 701.19c, for any object: a dying creature with toughness above 0 and a regeneration shield
stays on the battlefield, tapped, with its damage removed and one shield used. -/
theorem sba_regen (o : Obj) (hd : dies o = true) (ht : tough o > 0) (hr : o.regen > 0) :
    (sbaObj o).zone = o.zone ∧ (sbaObj o).tapped = true ∧ (sbaObj o).damage = 0 ∧ (sbaObj o).regen = o.regen - 1 := by
  unfold sbaObj; simp [hd, ht, hr]

/-- and nothing that isn't dying ever changes zone in an SBA pass (only annihilation). -/
theorem sba_stays (o : Obj) (hd : dies o = false) : (sbaObj o).zone = o.zone := by
  unfold sbaObj annihilate; simp [hd]

/-! Simultaneity (510.2) spot checks: reordering attackers (and blocks across different
attackers) doesn't change the result. Order of blockers on ONE attacker is the attacker's
damage-split choice, so it may matter by design. -/

def sameG (a b : Game) : Bool :=
  a.objs.map (fun o => (o.zone, o.damage)) == b.objs.map (fun o => (o.zone, o.damage)) &&
  a.life == b.life && a.life2 == b.life2

theorem order_free :
    sameG (combatAll gAll [1, 4] [(2, 1), (3, 1), (5, 4)]) (combatAll gAll [4, 1] [(5, 4), (2, 1), (3, 1)]) ∧
    sameG (combatFS gFight [1, 2, 4] [(3, 1)]) (combatFS gFight [2, 4, 1] [(3, 1)]) := by decide

/-! 509.1c on Core, XMage's @Ignore'd case (AttackBlockRestrictionsTest
MustBeBlockedWithMenace_all_blockers): a menace attacker that "must be blocked if able",
two 1/1 potential blockers. Restrictions first (declaration must survive legalBlocks
unchanged), then maximise obeyed requirements. XMage can't auto-fix 1 -> 2 blockers;
the rule's answer is: both block. -/

def subsetsOf : List Nat → List (List Nat)
  | [] => [[]]
  | x :: t => (subsetsOf t).flatMap fun s => [s, x :: s]

def declsFor (a : Nat) (bs : List Nat) : List (List (Nat × Nat)) :=
  (subsetsOf bs).map fun s => s.map fun b => (b, a)

def restrictionOk (g : Game) (d : List (Nat × Nat)) : Bool := legalBlocks g d == d

def mustBeBlockedScore (a : Nat) (d : List (Nat × Nat)) : Nat := if d.any (·.2 == a) then 1 else 0

def bestDecl (g : Game) (a : Nat) (bs : List Nat) : List (Nat × Nat) :=
  let legal := (declsFor a bs).filter (restrictionOk g)
  legal.foldl (fun acc d => if mustBeBlockedScore a d > mustBeBlockedScore a acc then d else acc) []

def gMenaceReq : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 4, toughness := 3, menace := true },
             { id := 2, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 },
             { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 }],
    life := 20 }

theorem menace_must_be_blocked :
    (bestDecl gMenaceReq 1 [2, 3]).length = 2 ∧
    -- with only one potential blocker, no legal declaration blocks it: requirement can't be met
    bestDecl gMenaceReq 1 [2] = [] := by decide

/-! Signed effective power (208.3, 122.1): can be negative, as XMage displays. Combat damage
uses the 0-floored value (510.1a). The two agree by construction: -/

def effPow (g : Game) (o : Obj) : Int :=
  ((if o.byTough || o.byToughEot || g.objs.any (fun d => d.dorans && d.zone == .battlefield)
    then o.toughness else o.power : Nat) : Int) + o.counters - o.minus - o.eotShrink

theorem pw_is_floor (g : Game) (id : Nat) (o : Obj) (h : find g id = some o) :
    (pw g id : Int) = max 0 (effPow g o) := by
  unfold pw effPow; simp [h]; omega

-- Wall of Omens after two wither counters: -2/2, as XMage asserts
theorem wall_neg_power : effPow { objs := [], life := 20 } { id := 2, zone := .battlefield, toughness := 4, minus := 2 } = -2 := by decide

/-! Defender, can't block, can't be blocked, indestructible (702.3b, 702.12b, 704.5f-h). -/
def gEv : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 0, toughness := 4, defender := true },
             { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 2, unblockable := true },
             { id := 3, zone := .battlefield, creature := true, power := 3, toughness := 3, indestructible := true },
             { id := 4, zone := .battlefield, creature := true, power := 5, toughness := 5, controller := 2 },
             { id := 5, zone := .battlefield, creature := true, power := 1, toughness := 1, cantBlock := true, controller := 2 }],
    life := 20 }

/-- defender can't attack; the unblockable 2/2 and the indestructible 3/3 can't be blocked by
the can't-block 1/1; the 5/5 blocks the indestructible 3/3, which survives 5 damage. -/
theorem evasion_bundle :
    let g := combatK gEv [1, 2, 3] [(5, 2), (4, 3)]
    g.life2 = 18 ∧ g.objs.map (·.zone) = [.battlefield, .battlefield, .battlefield, .battlefield, .battlefield] ∧
    (g.objs.map (·.tapped)) = [false, true, true, false, false] ∧
    -- 0 toughness still kills an indestructible creature (704.5f is not destruction)
    (sbaLoop { objs := [{ id := 9, zone := .battlefield, creature := true, toughness := 1, minus := 1, indestructible := true }], life := 20 } 4).objs.map (·.zone) = [.graveyard] := by decide

/-! Firebreathing-style activated pump (602.2, 611.2a): "{cost}: this creature gets +N/+N
until end of turn". No tap in the cost, so it can be activated repeatedly (602.5b none).
Each activation puts an ability on the stack aimed at its own source; resolution reuses
spellEffect's pump; cleanup removes it (514.2). Cost = generic mana from the pool. -/

def activatePump (g : Game) (src n cost : Nat) : Game :=
  match find g src with
  | some s =>
    if exists' s && cost ≤ g.pool then
      let a : Obj := { id := nextId g, zone := .stack, isAbility := true, target := some src,
                       pump := n, controller := s.controller }
      { g with objs := g.objs ++ [a], stack := a.id :: g.stack, pool := g.pool - cost }
    else g
  | none => g

def gFire : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2 },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3, controller := 2 }],
    life := 20, pool := 2 }

/-- {1}: +1/+1, activated before combat with pool 2 (third activation unpaid): 4/4 kills the 3/3 and survives;
a third activation can't be paid; cleanup returns it to 2/2. -/
theorem firebreathing :
    let pumped := passAll (activatePump (activatePump (activatePump gFire 1 1 1) 1 1 1) 1 1 1) 8
    let g := cleanup (combatAll pumped [1] [(2, 1)])
    (pumped.objs.find? (·.id == 1)).map (·.power) = some 4 ∧
    (g.objs.take 2).map (fun o => (o.zone, o.power, o.toughness)) = [(.battlefield, 2, 2), (.graveyard, 3, 3)] := by decide

/-! Draw spells and ETB life gain (121.1, 603.6a simplified to immediate). -/
def gDraw : Game :=
  { objs := [{ id := 1, zone := .hand, drawN := 2 }, { id := 2, zone := .library }, { id := 3, zone := .library },
             { id := 4, zone := .library },
             { id := 5, zone := .hand, creature := true, toughness := 2, permanentCard := true, etbGain := 2 }],
    life := 20 }
theorem draw_and_etb :
    let g := passAll (castSpell (passAll (castSpell gDraw 1).1 4) 5).1 4
    g.objs.map (·.zone) = [.graveyard, .hand, .hand, .library, .battlefield] ∧ g.life = 22 := by decide

/-! minus N/minus N until end of turn (611.2a, 704.5f): a 2/2 given minus 2/minus 2 dies to 0 toughness even if
indestructible-less or not; a 3/3 given minus 1/minus 1 survives and is back to 3/3 after cleanup. -/
def gShr : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2, controller := 2 },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3, controller := 2 },
             { id := 3, zone := .hand, target := some 1, shrink := 2 },
             { id := 4, zone := .hand, target := some 2, shrink := 1 }],
    life := 20 }
theorem shrink_eot :
    let g := passAll (castSpell (passAll (castSpell gShr 3).1 4) 4).1 4
    (g.objs.take 2).map (·.zone) = [.graveyard, .battlefield] ∧
    ((g.objs.find? (·.id == 2)).map tough) = some 2 ∧
    ((cleanup g).objs.find? (·.id == 2)).map tough = some 3 := by decide

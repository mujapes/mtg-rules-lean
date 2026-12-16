import CR.GameCombatStep
import CR.GameMove
import CR.GameDamage
import CR.GameStrike
import CR.ShieldMerge
/-!
# 120.3 results of damage, as ONE general table over source keywords and target kind

* 120.3a to a player, no infect: life loss          * 120.3b to a player, infect: poison counters
* 120.3c to a planeswalker: loyalty counters removed * 120.3h to a battle: defense counters removed
* 120.3d to a creature, wither/infect: minus-one counters * 120.3e to a creature, neither: marked damage
* 120.3f lifelink: source's controller gains that much, IN ADDITION to the other results
* 120.3g toxic (combat damage to a player): + total toxic value poison counters, in addition
* 702.2b deathtouch: the creature is marked as dealt deathtouch damage (read by 704.5h)
* 120.8 / 120.3 0 damage is not dealt: no results at all
* 702.15c/702.90d last known information: `src` is the source's characteristics as last
  seen (a value, not a lookup), so a source that left still decides its results.
A creature that is also a planeswalker/battle gets every applicable result (120.3 lists apply
independently).
-/
namespace CR.Gm
open CR

abbrev Flag.wither : Nat := SB.Flag.wither     -- bits live in SBA.lean (Flag.all, Flag.distinct)
abbrev Flag.infect : Nat := SB.Flag.infect
abbrev Flag.lifelink : Nat := SB.Flag.lifelink

/-- what kind of object the damaged permanent is (several can hold) -/
structure Kind where
  creature : Bool
  pw : Bool
  battle : Bool

inductive Res where
  | loseLife (p : Nat) (n : Nat)
  | poison (p : Nat) (n : Nat)
  | gain (p : Nat) (n : Nat)
  | marked (o : Nat) (n : Nat)
  | minusCtr (o : Nat) (n : Nat)
  | loyaltyOff (o : Nat) (n : Nat)
  | defenseOff (o : Nat) (n : Nat)
  | deathtouched (o : Nat)
deriving DecidableEq, Repr

/-- the results of `n` damage from a source with characteristics `src` (controller `ctl`,
total toxic `tox`) to target `t`; `combat` for 120.3g. -/
def results (src : SB.Perm) (ctl tox : Nat) (combat : Bool) (kind : Nat → Kind) (t : Tgt) (n : Nat) : List Res :=
  if n = 0 then [] else
  (match t with
   | .pl p =>
       (if src.has Flag.infect then [Res.poison p n] else [Res.loseLife p n]) ++
       (if combat && tox > 0 then [Res.poison p tox] else [])
   | .obj o =>
       let k := kind o
       (if k.creature then
          (if src.has Flag.wither || src.has Flag.infect then [Res.minusCtr o n] else [Res.marked o n]) ++
          (if src.has SB.Flag.deathtouch then [Res.deathtouched o] else [])
        else []) ++
       (if k.pw then [Res.loyaltyOff o n] else []) ++
       (if k.battle then [Res.defenseOff o n] else [])) ++
  (if src.has Flag.lifelink then [Res.gain ctl n] else [])

/-! ## Theorems (every source, target, amount) -/

/-- 120.8: zero damage has no result -/
theorem zero_nothing (src ctl tox combat kind t) : results src ctl tox combat kind t 0 = [] := by simp [results]

/-- 120.3b: infect damage never makes a player lose life -/
theorem infect_no_loss (src : SB.Perm) (ctl tox combat kind p n q m) (h : src.has Flag.infect = true) :
    Res.loseLife q m ∉ results src ctl tox combat kind (.pl p) n := by
  simp only [SB.Perm.has] at h
  by_cases hn : n = 0 <;> by_cases hc : (combat && decide (tox > 0)) = true <;>
    by_cases hl : src.kw.testBit Flag.lifelink = true <;> simp [results, h, hn, hc, hl]

/-- 120.3d: wither/infect damage is never marked on anything -/
theorem wither_not_marked (src : SB.Perm) (ctl tox combat kind t n o m) (h : src.has Flag.wither = true ∨ src.has Flag.infect = true) :
    Res.marked o m ∉ results src ctl tox combat kind t n := by
  simp only [SB.Perm.has] at h
  have hw : (src.kw.testBit Flag.wither || src.kw.testBit Flag.infect) = true := by rcases h with h | h <;> simp [h]
  by_cases hn : n = 0 <;> by_cases hl : src.kw.testBit Flag.lifelink = true <;>
    by_cases hi : src.kw.testBit Flag.infect = true <;> by_cases hd : src.kw.testBit SB.Flag.deathtouch = true <;>
    cases t <;> simp [results, hw, hn, hl, hi, hd] <;> (try split <;> simp) <;> (try split <;> simp) <;> (try split <;> simp) <;> (try simp_all)

/-- 120.3f: lifelink gains exactly the damage amount, whatever else happens -/
theorem lifelink_gains (src : SB.Perm) (ctl tox combat kind t n) (h : src.has Flag.lifelink = true) (hn : n ≠ 0) :
    Res.gain ctl n ∈ results src ctl tox combat kind t n := by
  simp only [SB.Perm.has] at h; simp [results, hn, h]

/-- 120.3a: a plain source's damage to a player is exactly that much life loss -/
theorem plain_player (src : SB.Perm) (ctl tox kind p n) (hi : src.has Flag.infect = false)
    (hl : src.has Flag.lifelink = false) (hn : n ≠ 0) :
    results src ctl tox false kind (.pl p) n = [Res.loseLife p n] := by
  simp only [SB.Perm.has] at hi hl; simp [results, hn, hi, hl]

/-- 120.3e: a plain source's damage to a (non-planeswalker, non-battle) creature is exactly marked damage -/
theorem plain_creature (src : SB.Perm) (ctl tox combat kind o n) (hk : kind o = ⟨true, false, false⟩)
    (hw : src.has Flag.wither = false) (hi : src.has Flag.infect = false) (hd : src.has SB.Flag.deathtouch = false)
    (hl : src.has Flag.lifelink = false) (hn : n ≠ 0) :
    results src ctl tox combat kind (.obj o) n = [Res.marked o n] := by
  simp only [SB.Perm.has] at hw hi hd hl; simp [results, hn, hk, hw, hi, hd, hl]

/-! ## Applying the results on the game (all at once per damage event, 120.3) -/

/-- one result on the game; object results only touch a present object (608.2b) -/
def applyRes (src : Nat) (g : Game) : Res → Game
  | .loseLife p n => prim src g (.dmgPl p n)
  | .gain p n => prim src g (.life p n)
  | .marked o n => prim src g (.dmg o n)
  | .minusCtr o n => prim src g (.minus o n)
  | .poison p n => prim src g (.poison p n)   -- R84 (GAPS 358): gated by Gm.liveP like the other player prims
  | .loyaltyOff o n => if !present g o then g else
      onObj g o fun x => { x with p := { x.p with loyalty := x.p.loyalty - n } }
  | .defenseOff o n => if !present g o then g else
      onObj g o fun x => { x with p := { x.p with defense := x.p.defense - n } }
  | .deathtouched o => if !present g o then g else
      onObj g o fun x => { x with p := { x.p with dt := true } }

/-- damage to a permanent with a shield counter (122.1c) is prevented: no damage is dealt, so it
has no results at all (615.6 "it never happens"; 120.3: results come from damage dealt): no
lifelink gain, no deathtouch mark, no wither/infect counters; only the counter is removed -/
def shieldHit (g : Game) : Tgt → Nat → Bool
  | .obj o, n => shieldedAt g o && n != 0
  | .pl _, _ => false

/-- 120.1a (R34): no creature, planeswalker or battle kind: damage can't be dealt to it -/
def noKind (k : Kind) : Bool := !k.creature && !k.pw && !k.battle

/-- deal `n` damage from a source (characteristics `sp`, last known) to `t` -/
def dealDmg (sp : SB.Perm) (ctl tox : Nat) (combat : Bool) (kind : Nat → Kind) (g : Game) (t : Tgt) (n : Nat) : Game :=
  match t with
  | .obj o => if noKind (kind o) then g else   -- 120.1a (R34): nothing at all, not even a shield counter
      if shieldHit g (.obj o) n then prim sp.id g (.dmg o n)   -- prevented: one counter off, no event
      else (results sp ctl tox combat kind t n).foldl (applyRes sp.id) g
  | .pl _ => (results sp ctl tox combat kind t n).foldl (applyRes sp.id) g

/-- 120.1a (R34): damage to an object that is not a creature, planeswalker or battle changes nothing -/
theorem dealDmg_noKind (sp ctl tox combat kind) (g : Game) (o n : Nat) (h : noKind (kind o) = true) :
    dealDmg sp ctl tox combat kind g (.obj o) n = g := by
  simp [dealDmg, h]

theorem dealDmg_zero (sp ctl tox combat kind) (g : Game) (t) : dealDmg sp ctl tox combat kind g t 0 = g := by
  cases t <;> simp [dealDmg, shieldHit, zero_nothing]

/-- 122.1c + 615.6 + 120.3: damage to a shielded permanent from ANY source (lifelink, deathtouch,
wither, infect or not) changes exactly what plain damage would: one shield counter is removed,
nothing else; in particular no player gains life and no counters are put on it -/
theorem dealDmg_shielded (sp : SB.Perm) (ctl tox combat kind) (g : Game) (o n : Nat) (hk : noKind (kind o) = false)
    (hs : shieldedAt g o = true) (hn : n ≠ 0) :
    dealDmg sp ctl tox combat kind g (.obj o) n = prim sp.id g (.dmg o n) := by
  simp [dealDmg, shieldHit, hs, hn, hk]

/-- ... and that is: players untouched, no new event -/
theorem dealDmg_shielded_inert (sp : SB.Perm) (ctl tox combat kind) (g : Game) (o n : Nat)
    (hs : shieldedAt g o = true) (hn : n ≠ 0) :
    (dealDmg sp ctl tox combat kind g (.obj o) n).pls = g.pls ∧ (dealDmg sp ctl tox combat kind g (.obj o) n).evs = g.evs := by
  by_cases hk : noKind (kind o) = true
  · simp [dealDmg, hk]
  rw [dealDmg_shielded sp ctl tox combat kind g o n (by simpa using hk) hs hn]
  by_cases hp : dmgAt g o = true
  · simp [prim, hn, hp, hs, onObj]
  · simp [prim, hp]

/-- 120.3a on the game: plain damage to a player = the old plain life-loss primitive (so every
earlier theorem about plain combat damage still describes what happens) -/
theorem dealDmg_plain_player (sp : SB.Perm) (ctl tox kind) (g : Game) (p n) (hi : sp.has Flag.infect = false)
    (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0) :
    dealDmg sp ctl tox false kind g (.pl p) n = prim sp.id g (.dmgPl p n) := by
  simp [dealDmg, plain_player sp ctl tox kind p n hi hl hn, applyRes]

theorem dealDmg_plain_creature (sp : SB.Perm) (ctl tox combat kind) (g : Game) (o n) (hk : kind o = ⟨true, false, false⟩)
    (hw : sp.has Flag.wither = false) (hi : sp.has Flag.infect = false) (hd : sp.has SB.Flag.deathtouch = false)
    (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0) :
    dealDmg sp ctl tox combat kind g (.obj o) n = prim sp.id g (.dmg o n) := by
  have hk0 : noKind (kind o) = false := by simp [noKind, hk]
  simp only [dealDmg, hk0, Bool.false_eq_true, ite_false]; split
  · rfl
  · simp [plain_creature sp ctl tox combat kind o n hk hw hi hd hl hn, applyRes]

/-- 120.3b + 704.5c: infect damage to a player raises poison by exactly n and leaves life alone -/
theorem infect_poison (sp : SB.Perm) (ctl kind) (g : Game) (p n) (hi : sp.has Flag.infect = true)
    (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0) (hv : liveP g p = true) :
    dealDmg sp ctl 0 false kind g (.pl p) n =
      stampSpecialCounter { g with pls := g.pls.modify p fun q => { q with poison := q.poison + n } } p .poison := by
  simp only [SB.Perm.has] at hi hl; simp [dealDmg, results, hn, hi, hl, applyRes, prim, hv]

/-! ## Combat damage step with full damage results (510.2 + 120.3) -/

/-- characteristics of a damage source as they are BEFORE any of this step's damage
(510.2 simultaneous; 702.15c/702.90d last known information). Unknown source: blank. -/
def srcOf (g : Game) (i : Nat) : SB.Perm :=
  match findBf g i with
  | some o => o.p
  | none => (g.lki.reverse.find? (·.id == i)).getD { id := i, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 0 }   -- W1: gone from the battlefield: its last known information (newest Game.lki record), 608.2h, 702.2e/15c/80b/90d

/-- 510.2: every assignment's results, sources read once from the pre-damage game `g0` -/
def damageStepR (tox : Nat → Nat) (kind : Nat → Kind) (g0 : Game) (dealers : List Nat)
    (asg : List (Nat × Tgt × Nat)) : Game :=
  (shMerge g0 (mergeDamageAssignments (asg.filter (dealsNow g0 dealers))) []).foldl
    (fun g a => let sp := srcOf g0 a.1; dealDmg sp sp.ctrl (tox a.1) true kind g a.2.1 a.2.2) g0

/-- 510.4: a creature that doesn't deal damage in this step changes nothing -/
theorem nondealerR (tox kind) (g : Game) (dealers : List Nat) (asg) (a : Nat × Tgt × Nat)
    (h : dealers.contains a.1 = false) :
    damageStepR tox kind g dealers (a :: asg) = damageStepR tox kind g dealers asg := by
  simp only [damageStepR, List.filter_cons, dealsNow, h, Bool.false_and]; rfl

/-- the source id only names the source in events: the board doesn't depend on it, nor do the
players for damage to an object -/
theorem prim_src_state (s s' : Nat) (g : Game) (t n : Nat) :
    (prim s g (.dmg t n)).objs = (prim s' g (.dmg t n)).objs ∧ (prim s g (.dmg t n)).pls = (prim s' g (.dmg t n)).pls := by
  simp only [prim]; (try split) <;> simp

/-- R108: no object of the game carries a commander designation (then combat damage records nothing) -/
def noCmd (g : Game) : Prop := ∀ o ∈ g.objs, o.cmdr = none

theorem cmdKey_noCmd (g : Game) (s : Nat) (h : noCmd g) : cmdKey g s = none := by
  unfold cmdKey; split
  · rename_i o ho; have := h o (List.mem_of_find?_eq_some ho); simp [this]
  · rfl

theorem onObj_noCmd (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).cmdr = o.cmdr) (h : noCmd g) :
    noCmd (onObj g i f) := by
  intro o ho; simp only [onObj, List.mem_map] at ho; obtain ⟨x, hx, rfl⟩ := ho
  split
  · rw [hf]; exact h x hx
  · exact h x hx

theorem prim_noCmd (s : Nat) (g : Game) (q : Prim) (h : noCmd g) : noCmd (prim s g q) := by
  intro o ho
  cases q <;> simp only [prim] at ho <;> (try split at ho) <;>
    first
    | exact h o ho
    | (refine onObj_noCmd g _ _ ?_ h o ho; intro _; rfl)


/-- plain assignment: the source has none of wither/infect/deathtouch/lifelink and no toxic;
an object target is a plain creature (not planeswalker/battle) -/
def plainA (tox : Nat → Nat) (kind : Nat → Kind) (g0 : Game) (a : Nat × Tgt × Nat) : Prop :=
  (srcOf g0 a.1).has Flag.wither = false ∧ (srcOf g0 a.1).has Flag.infect = false ∧
  (srcOf g0 a.1).has SB.Flag.deathtouch = false ∧ (srcOf g0 a.1).has Flag.lifelink = false ∧
  tox a.1 = 0 ∧ (∀ o, a.2.1 = .obj o → kind o = ⟨true, false, false⟩)

theorem step_plain (tox kind) (g0 g : Game) (a : Nat × Tgt × Nat) (h : plainA tox kind g0 a) (hz : noCmd g) :
    (dealDmg (srcOf g0 a.1) (srcOf g0 a.1).ctrl (tox a.1) true kind g a.2.1 a.2.2).objs = (prim 0 g (toPrim a)).objs ∧
    (dealDmg (srcOf g0 a.1) (srcOf g0 a.1).ctrl (tox a.1) true kind g a.2.1 a.2.2).pls = (prim 0 g (toPrim a)).pls := by
  obtain ⟨hw, hi, hd, hl, ht, hk⟩ := h
  obtain ⟨src, t, n⟩ := a
  by_cases hn : n = 0
  · subst hn; cases t <;> simp [dealDmg_zero, toPrim, prim]
  cases t with
  | pl p =>
    have : dealDmg (srcOf g0 src) (srcOf g0 src).ctrl (tox src) true kind g (.pl p) n = prim (srcOf g0 src).id g (.dmgPl p n) := by
      simp only [SB.Perm.has] at hi hl; simp at ht
      simp [dealDmg, results, hn, hi, hl, ht, applyRes]
    rw [this]; by_cases hv : liveP g p <;> simp [toPrim, prim, hn, hv, cdmPls, cmdKey_noCmd g 0 hz]
  | obj o =>
    rw [dealDmg_plain_creature _ _ _ _ _ g o n (hk o rfl) hw hi hd hl hn]; exact prim_src_state _ _ _ _ _

/-- one primitive's objects and players depend only on the objects and players it starts from (R34: split
out of fold_agree, slowcheck) -/
theorem prim_agree (g h : Game) (ho : g.objs = h.objs) (hpl : g.pls = h.pls) (q : Prim) :
    (prim 0 g q).objs = (prim 0 h q).objs ∧ (prim 0 g q).pls = (prim 0 h q).pls := by
  cases q <;> simp only [prim, present, dmgAt, ctrsAt, onObj, setLife, liveP, cdmRec_eq, cdmPls, cmdKey, ho, hpl] <;> (try split) <;> (try split) <;> simp_all

/-- the state after a fold depends only on objs/pls of the start (both step kinds) -/
theorem fold_agree (tox kind) (g0 : Game) (l : List (Nat × Tgt × Nat)) (hp : ∀ a ∈ l, plainA tox kind g0 a) :
    ∀ g h : Game, g.objs = h.objs → g.pls = h.pls → noCmd h →
      (l.foldl (fun g a => let sp := srcOf g0 a.1; dealDmg sp sp.ctrl (tox a.1) true kind g a.2.1 a.2.2) g).objs =
        (l.foldl (fun g a => prim 0 g (toPrim a)) h).objs ∧
      (l.foldl (fun g a => let sp := srcOf g0 a.1; dealDmg sp sp.ctrl (tox a.1) true kind g a.2.1 a.2.2) g).pls =
        (l.foldl (fun g a => prim 0 g (toPrim a)) h).pls := by
  induction l with
  | nil => intro g h ho hp' _; exact ⟨ho, hp'⟩
  | cons a l ih =>
    intro g h ho hpl hz
    simp only [List.foldl_cons]
    have hs := step_plain tox kind g0 g a (hp a (by simp)) (by rw [show noCmd g = noCmd h by simp [noCmd, ho]]; exact hz)
    have hq : ∀ q : Prim, (prim 0 g q).objs = (prim 0 h q).objs ∧ (prim 0 g q).pls = (prim 0 h q).pls :=
      fun q => prim_agree g h ho hpl q
    apply ih (fun b hb => hp b (by simp [hb])) _ _ _ _ (prim_noCmd 0 h _ hz)
    · rw [hs.1, (hq _).1]
    · rw [hs.2, (hq _).2]

/-- 510.2 + 120.3: with only plain sources and plain targets, the full-results damage step gives
exactly the same board and players as the original damage step (every earlier combat theorem
about objects and life totals carries over) -/
theorem damageStepR_plain (tox kind) (g : Game) (dealers) (asg : List (Nat × Tgt × Nat))
    (hp : ∀ a ∈ asg, plainA tox kind g a) (hsh : ∀ a ∈ asg, ∀ t, a.2.1 = .obj t → shieldedAt g t = false) (hz : noCmd g) :
    (damageStepR tox kind g dealers asg).objs = (damageStep g dealers asg).objs ∧
    (damageStepR tox kind g dealers asg).pls = (damageStep g dealers asg).pls := by
  unfold damageStepR damageStep runPrims
  rw [shMerge_none g _ [] (fun a ha => hsh a (List.mem_filter.mp ha).1), List.foldl_map]
  exact fold_agree tox kind g _ (fun a ha => hp a (List.mem_filter.mp ha).1) g g rfl rfl hz

/-- 510.2 combat damage step of the flow with full 120.3 results (replaces GameDamage.deal) -/
def dealR (tox : Nat → Nat) (kind : Nat → Kind) (dp : Nat) (fd : FD) (asg : List (Nat × Tgt × Nat)) : FD :=
  if canDeal fd && asgOK fd.fb.fa.fs.ps.s.g fd.fb dp asg then
    { setG fd (damageStepR tox kind fd.fb.fa.fs.ps.s.g (dealers fd.fb) asg) with dealt := true }
  else fd

/-- dealt once per step, like deal -/
theorem dealR_once (tox kind dp) (fd : FD) (a) (h : fd.dealt = true) : dealR tox kind dp fd a = fd := by
  simp [dealR, canDeal, h]

/-- illegal assignments change nothing, exactly like deal -/
theorem dealR_illegal (tox kind dp) (fd : FD) (a) (h : asgOK fd.fb.fa.fs.ps.s.g fd.fb dp a = false) :
    dealR tox kind dp fd a = fd ∧ deal dp fd a = fd := by
  simp [dealR, deal, h]

/-- first/double strike flow (510.4) with full 120.3 damage results in each damage step -/
def dealXR (tox : Nat → Nat) (kind : Nat → Kind) (dp : Nat) (x : FX) (asg : List (Nat × Tgt × Nat)) : FX :=
  dealXG (damageStepR tox kind) dp x asg

theorem dealXR_no_third (tox kind dp) (x : FX) (asg) (h : x.stage = 2) : dealXR tox kind dp x asg = x :=
  no_third_stepG _ dp x asg h

/-- no assignments, no change -/
theorem damageStepR_nil (tox kind) (g : Game) (dealers) : damageStepR tox kind g dealers [] = g := rfl

end CR.Gm

import CR.DmgResult
import CR.GameReplace
/-!
# 120.3 damage results IN THE GAME LOOP (R15, GAPS 306 follow-up)

The loop's combat damage (GameValidStackP7.damageStepR) used to apply plain damage after the
614-616 replacement step. `primRD` is the same replacement step followed by the 120.3 results of
the damage event that is actually dealt, with the source's characteristics `sp` read ONCE from the
pre-damage game (510.2; 702.15c/702.90d last known information):

* 120.3a/702.90b to a player: life loss, or (infect) that many poison counters and no life loss
* 120.3d/702.80/702.90 to a creature from a wither/infect source: minus-one counters, no marked damage
* 120.3e otherwise marked damage; 120.3c/h loss of planeswalker loyalty and battle defense
* 702.2b deathtouch: the creature is marked `dt` (read by 704.5h)
* 120.3f/702.15b lifelink: the source's controller gains that much life, in addition
* 615.6/122.1c: an event prevented (replaced by nothing, or stopped by a shield counter) is not
  dealt: NONE of these results (only the shield counter comes off)

The wither, infect and deathtouch paths use the same `damageMarks` test as ordinary damage.
A creature battle also loses defense counters.
-/
namespace CR.Gm
open CR

/-- the permanent takes marked damage (hurt's condition): a creature for 120.3d/702.2b -/
abbrev marks := damageMarks

/-- 120.3d/e: wither/infect (w) puts minus-one counters where plain damage would be marked -/
def hurtR (w : Bool) (n : Nat) (p : SB.Perm) : SB.Perm :=
  if w && marks p then { hurt n p with damage := p.damage, minus := p.minus + n } else hurt n p

/-- 122.1c shield first; otherwise damage with its results on the permanent (dt for deathtouch) -/
def hitR (w d : Bool) (n : Nat) (p : SB.Perm) : SB.Perm :=
  if shielded p then { p with ctrs := p.ctrs.erase SB.CK.shield }
  else let q := hurtR w n p; if d && marks p then { q with dt := true } else q

def witherish (sp : SB.Perm) : Bool := sp.has Flag.wither || sp.has Flag.infect

/-- 702.164 toxic (R17): a parameterised keyword (Perm.kwp entry (toxBit, N)); bit number new to the tree -/
def toxBit : Nat := 30

/-- 702.164b: total toxic value = the sum of the N of every toxic instance the source has -/
def toxOf (sp : SB.Perm) : Nat := ((sp.kwp.filter (·.1 == toxBit)).map (·.2)).sum

/-- 120.3g/702.164c: combat damage to a player from a source with toxic: that many poison counters more -/
def toxG (sp : SB.Perm) (pl : Nat) (cmb : Bool) (g : Game) : Game :=
  if cmb && 0 < toxOf sp then
    let event := ReplOne.REv.prim sp.id (.poison pl (toxOf sp))
    if ReplGame.costProhibited g event then
      ReplGame.wbG (ReplGame.traceG g event) g
    else stampSpecialCounter { g with pls := g.pls.modify pl (fun q => { q with poison := q.poison + toxOf sp }) } pl .poison
  else g

/-- Apply lifelink only when its controller can gain life. -/
def gainFromDamage (src : Nat) (g : Game) (pl n : Nat) : Game :=
  let e := ReplOne.REv.prim src (.life pl n)
  if ReplGame.costProhibited g e then ReplGame.wbG (ReplGame.traceG g e) g
  else prim src g (.life pl n)

theorem gainFromDamage_objs (src : Nat) (g : Game) (pl n : Nat) :
    (gainFromDamage src g pl n).objs = g.objs := by
  simp only [gainFromDamage]
  split
  · unfold ReplGame.wbG; split <;> rfl
  · simp only [prim]; split <;> rfl

theorem gainFromDamage_prohibited (src : Nat) (g : Game) (pl n : Nat)
    (h : ReplGame.costProhibited g (.prim src (.life pl n)) = true) :
    (gainFromDamage src g pl n).evs = g.evs := by
  simp only [gainFromDamage, h, ite_true, ReplGame.wbG]
  split <;> rfl

/-- Damage still happened when a prohibition canceled its life-loss result. -/
def damageWithoutLifeLoss (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) : Game :=
  let e := ReplOne.REv.prim src (.life pl (-(n : Int)))
  let after := ReplGame.wbG (ReplGame.traceG g e) g
  { cdmRec after src pl n cmb after with evs := after.evs ++ [.dmgPl src pl n cmb] }

def damageLifeLossBlocked (src : Nat) (g : Game) (pl n : Nat) : Bool :=
  n != 0 && liveP g pl && ReplGame.costProhibited g (.prim src (.life pl (-(n : Int))))

def damagePlayer (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) : Game :=
  if damageLifeLossBlocked src g pl n then damageWithoutLifeLoss src g pl n cmb
  else prim src g (.dmgPl pl n cmb)

theorem damagePlayer_blocked_events (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool)
    (h : damageLifeLossBlocked src g pl n = true) :
    (damagePlayer src g pl n cmb).evs = g.evs ++ [.dmgPl src pl n cmb] := by
  simp only [damagePlayer, h, ite_true, damageWithoutLifeLoss, cdmRec_eq, ReplGame.wbG]
  split <;> rfl

theorem damagePlayer_blocked_life (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) (q : Nat)
    (h : damageLifeLossBlocked src g pl n = true) :
    ((damagePlayer src g pl n cmb).pls[q]?).map (·.life) = (g.pls[q]?).map (·.life) := by
  simp only [damagePlayer, h, ite_true, damageWithoutLifeLoss, cdmRec_eq, cdmPls_life, ReplGame.wbG]
  split <;> rfl

theorem damagePlayer_objs (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) :
    (damagePlayer src g pl n cmb).objs = g.objs := by
  simp only [damagePlayer]; split
  · simp only [damageWithoutLifeLoss, cdmRec_eq, ReplGame.wbG]; split <;> rfl
  · simp only [prim]; split <;> rfl

/-- Damage with infect still happened when poison placement was prohibited. -/
def infectDamageWithoutPoison (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) : Game :=
  let event := ReplOne.REv.prim src (.poison pl n)
  let after := ReplGame.wbG (ReplGame.traceG g event) g
  { after with
    pls := cdmPls g src pl n cmb g.pls
    evs := g.evs ++ [.dmgPl src pl n cmb] }

/-- Infect proposes poison counters instead of life loss. A prohibition
cancels placement without canceling combat damage or its other results. -/
def infectDamagePlayer (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) : Game :=
  if ReplGame.costProhibited g (.prim src (.poison pl n)) then
    infectDamageWithoutPoison src g pl n cmb
  else stampSpecialCounter
    { g with
      pls := cdmPls g src pl n cmb (g.pls.modify pl (fun q => { q with poison := q.poison + n }))
      evs := g.evs ++ [.dmgPl src pl n cmb] } pl .poison

@[simp] theorem infectDamagePlayer_evs (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) :
    (infectDamagePlayer src g pl n cmb).evs = g.evs ++ [.dmgPl src pl n cmb] := by
  unfold infectDamagePlayer; split <;> rfl

theorem infectDamagePlayer_prohibited (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool)
    (blocked : ReplGame.costProhibited g (.prim src (.poison pl n)) = true) (seat : Nat) :
    ((infectDamagePlayer src g pl n cmb).pls[seat]?).map (·.poison) =
      (g.pls[seat]?).map (·.poison) := by
  simp [infectDamagePlayer, blocked, infectDamageWithoutPoison, cdmPls_poison]

/-- Damage that places minus counters renews their kind's timestamp. A shield
prevents both the damage event and the placement. -/
def damageObjectBook (sp : SB.Perm) (src t n : Nat) (g : Game) : Game :=
  if shieldedAt g t then g else
    let logged := { g with evs := g.evs ++ damageObjectEvents g src t n }
    if witherish sp && g.objs.any (fun o => o.p.id == t && o.zone == .battlefield && marks o.p) then
      stampSpecialCounter logged t .minus
    else logged

def damageObject (sp : SB.Perm) (src t n : Nat) (g : Game) : Game :=
  { damageObjectBook sp src t n g with
    objs := (onObj g t (fun o => { o with
      p := hitR (witherish sp) (sp.has SB.Flag.deathtouch) n o.p })).objs }

@[simp] theorem damageObject_evs (sp : SB.Perm) (src t n : Nat) (g : Game) :
    (damageObject sp src t n g).evs =
      if shieldedAt g t then g.evs else g.evs ++ damageObjectEvents g src t n := by
  unfold damageObject damageObjectBook
  split
  · rfl
  · split <;> rfl

@[simp] theorem damageObject_objs (sp : SB.Perm) (src t n : Nat) (g : Game) :
    (damageObject sp src t n g).objs =
      (onObj g t (fun o => { o with
        p := hitR (witherish sp) (sp.has SB.Flag.deathtouch) n o.p })).objs := rfl

@[simp] theorem damageObject_pls (sp : SB.Perm) (src t n : Nat) (g : Game) :
    (damageObject sp src t n g).pls = g.pls := by
  unfold damageObject damageObjectBook
  split
  · rfl
  · split <;> rfl

/-- An unshielded wither result replaces the timestamp of the target's minus counters. -/
theorem damageObject_wither_stamp (sp : SB.Perm) (src t n : Nat) (g : Game)
    (wither : witherish sp = true) (unshielded : shieldedAt g t = false)
    (o : GO) (mem : o ∈ g.objs) (target : o.p.id = t) (zone : o.zone = .battlefield)
    (takesCounters : marks o.p = true) :
    (damageObject sp src t n g).fresh = g.fresh + 1 ∧
      (damageObject sp src t n g).ext counterStampTag =
        [Int.ofNat t, SpecialCounterKind.minus.key, Int.ofNat g.fresh] ::
          (g.ext counterStampTag).filter
            (fun row => row.take 2 != [Int.ofNat t, SpecialCounterKind.minus.key]) := by
  have selected : g.objs.any (fun o => o.p.id == t && o.zone == .battlefield && marks o.p) = true :=
    List.any_eq_true.mpr ⟨o, mem, by simp [target, zone, takesCounters]⟩
  simpa only [damageObject, damageObjectBook, unshielded, wither, selected,
    Bool.false_eq_true, Bool.true_and, if_false, if_true] using
    stampSpecialCounter_record { g with evs := g.evs ++ damageObjectEvents g src t n } t .minus

/-- one damage event that is dealt (after replacement) with its 120.3 results; other primitives as `prim` -/
def primD (sp : SB.Perm) (src : Nat) (g : Game) : Prim → Game
  | .dmg t n => if n = 0 ∨ !dmgAt g t then g else   -- 120.1a (R34)
      let g1 := damageObject sp src t n g
      if !shieldedAt g t && sp.has Flag.lifelink then gainFromDamage src g1 sp.ctrl n else g1
  | .dmgPl pl n cmb => if n = 0 ∨ !liveP g pl then g else   -- R84 (GAPS 358, 800.4a)
      let g1 : Game := if sp.has Flag.infect then
          infectDamagePlayer src g pl n cmb
        else damagePlayer src g pl n cmb
      let g2 := toxG sp pl cmb g1
      if sp.has Flag.lifelink then gainFromDamage src g2 sp.ctrl n else g2
  | q => prim src g q


/-- W1 (616.1, 615.7): the trace of the 616.1 loop on event e, step by step exactly as `replaceF`
walks it: (tag of the effect applied, amount before, amount after; 0 after = replaced by nothing) -/
def replTraceF (pick : List (Rep Prim) → Prim → Nat) : Nat → List (Rep Prim) → Prim → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | n + 1, rs, e =>
    match cands rs e with
    | [] => []
    | c :: cs =>
      let r := (c :: cs).getD (pick (c :: cs) e) c
      match r.rewrite e with
      | none => [(r.tag, e.amt, 0)]
      | some e' => (r.tag, e.amt, e'.amt) :: replTraceF pick n (rs.filter (·.tag != r.tag)) e'

def replTrace (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (e : Prim) : List (Nat × Nat × Nat) :=
  replTraceF pick rs.length rs e

/-- W1: the one extension-store tag the replacement write-back may change (ext-tags.md: 40, replacement/prevention records) -/
def repTag : Nat := 40

/-- R8 (item 8): Game.repW is DELETED. The card data's replacement list (RCtx.reps) is stateless: nothing of it
is written back; every replacement / prevention effect with state ("prevent the next N", one-shot) is a row of
the game's one list (tag 70, ReplGame.wbG writes it back). This step is the identity on the game (kept as a
definition so the old statements read unchanged). -/
def wbG (tr : List (Nat × Nat × Nat)) (g : Game) : Game :=
  if tr.isEmpty then g else { g with ext := fun s => if s = repTag then g.ext s else g.ext s }

theorem wbG_ext_other (tr : List (Nat × Nat × Nat)) (g : Game) (s : Nat) (h : s ≠ repTag) : (wbG tr g).ext s = g.ext s := by
  unfold wbG; split
  · rfl
  · simp [h]

theorem wbG_hooks (tr : List (Nat × Nat × Nat)) (g : Game) : (wbG tr g).entH = g.entH ∧ (wbG tr g).entJ = g.entJ ∧ (wbG tr g).objs = g.objs ∧ (wbG tr g).pls = g.pls ∧ (wbG tr g).evs = g.evs := by
  unfold wbG; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem replTrace_none (pick) (rs : List (Rep Prim)) (e : Prim) (h : ∀ r ∈ rs, r.applies e = false) :
    replTrace pick rs e = [] := by
  have hc : cands rs e = [] := by
    unfold cands; simp only
    have : rs.filter (·.applies e) = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
    simp [this]
  unfold replTrace; cases rs.length with
  | zero => rfl
  | succ n => simp [replTraceF, hc]

/-- 614-616 then 120.3: the event that comes out of the replacement loop is dealt with its results;
W1: the effects that applied write back first (wbG) -/
def primRD (sp : SB.Perm) (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) : Game :=
  if nullP q then g else
  match (replace pick rs q).1 with
  | none => wbG (replTrace pick rs q) g
  | some q' => primD sp src (wbG (replTrace pick rs q) g) q'

/-! ## Frame facts (needed by the loop's invariants) -/

theorem onObj_zt' (g : Game) (i : Nat) (f : SB.Perm → SB.Perm) :
    (onObj g i (fun o => { o with p := f o.p })).objs.map (fun o => (o.zone, o.token)) = g.objs.map (fun o => (o.zone, o.token)) := by
  unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _; simp only [Function.comp]; split <;> rfl

theorem onObj_ids' (g : Game) (i : Nat) (f : SB.Perm → SB.Perm) (hf : ∀ p, (f p).id = p.id) :
    (onObj g i (fun o => { o with p := f o.p })).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _; simp only [Function.comp]; split
  · simp [hf]
  · rfl

theorem hitR_id (w d : Bool) (n : Nat) (p : SB.Perm) : (hitR w d n p).id = p.id := by
  unfold hitR hurtR; split
  · rfl
  · split <;> split <;> rfl

/-- what every damage-loop step keeps: ids/zones, a monotone clock, (zone, token), and the outside lists -/
structure DKeeps (g g' : Game) : Prop where
  ids : g'.objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone))
  zt : g'.objs.map (fun o => (o.zone, o.token)) = g.objs.map (fun o => (o.zone, o.token))
  fresh : g.fresh ≤ g'.fresh
  outside : g'.outside = g.outside
  ctleffs : g'.ctleffs = g.ctleffs
  fcast : g'.fcast = g.fcast

theorem DKeeps.refl (g : Game) : DKeeps g g := ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
theorem DKeeps.trans {a b c : Game} (h1 : DKeeps a b) (h2 : DKeeps b c) : DKeeps a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, Nat.le_trans h1.3 h2.3, h2.4.trans h1.4, h2.5.trans h1.5, h2.6.trans h1.6⟩

theorem prim_dkeeps (src : Nat) (g : Game) (q : Prim) : DKeeps g (prim src g q) := by
  -- R24: one case per primitive (the old 4-goals-times-all-cases tactic tree hit 8.0M heartbeats
  -- once Prim.heal was added)
  have hO : ∀ (f : SB.Perm → SB.Perm) (_ : ∀ p, (f p).id = p.id) (t : Nat) (e : List Event),
      DKeeps g { onObj g t (fun o => { o with p := f o.p }) with evs := e } :=
    fun f hf t e => ⟨onObj_ids' g t f hf, onObj_zt' g t f, Nat.le_refl _, rfl, rfl, rfl⟩
  have hStamped (f : SB.Perm → SB.Perm) (hf : ∀ p, (f p).id = p.id)
      (t : Nat) (e : List Event) (kind : SpecialCounterKind) :
      DKeeps g (stampSpecialCounter
        { onObj g t (fun o => { o with p := f o.p }) with evs := e } t kind) :=
    ⟨onObj_ids' g t f hf, onObj_zt' g t f, Nat.le_succ _, rfl, rfl, rfl⟩
  cases q with
  | dmg t n => simp only [prim]; split; exact DKeeps.refl g; exact hO _ (hit_id n) t _
  | dmgPl pl n cmb => simp only [prim]; split; exact DKeeps.refl g; exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | plus t n =>
    simp only [prim]; split
    · exact DKeeps.refl g
    · exact hStamped (fun p => { p with plus := p.plus + n }) (fun _ => rfl) t _ _
  | minus t n =>
    simp only [prim]; split
    · exact DKeeps.refl g
    · exact hStamped (fun p => { p with minus := p.minus + n }) (fun _ => rfl) t _ _
  | life pl d => simp only [prim]; split; exact DKeeps.refl g; exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | poison pl n => simp only [prim]; split; exact DKeeps.refl g; exact ⟨rfl, rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  | ctr t k n =>
    simp only [prim]; split
    · exact DKeeps.refl g
    · exact ⟨onObj_ids' g t (addC k n) (addC_id k n), onObj_zt' g t (addC k n),
        Nat.le_succ _, rfl, rfl, rfl⟩
  | unctr t k n => simp only [prim]; split; exact DKeeps.refl g; exact hO (remC k n) (remC_id k n) t _
  | loy t n =>
    simp only [prim]; split
    · exact DKeeps.refl g
    · exact hStamped (fun p => { p with loyalty := p.loyalty + n }) (fun _ => rfl) t _ _
  | heal t n =>
    simp only [prim]; split
    · exact DKeeps.refl g
    · exact ⟨onObj_ids' g t (fun p => { p with damage := p.damage - n }) (fun _ => rfl),
        onObj_zt' g t (fun p => { p with damage := p.damage - n }), Nat.le_refl _, rfl, rfl, rfl⟩

theorem toxG_dkeeps (sp : SB.Perm) (pl : Nat) (cmb : Bool) (g : Game) : DKeeps g (toxG sp pl cmb g) := by
  unfold toxG; split
  · dsimp only
    split
    · unfold ReplGame.wbG; split <;> exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  · exact DKeeps.refl g

theorem gainFromDamage_dkeeps (src : Nat) (g : Game) (pl n : Nat) :
    DKeeps g (gainFromDamage src g pl n) := by
  simp only [gainFromDamage]
  split
  · unfold ReplGame.wbG; split <;> exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · exact prim_dkeeps _ _ _

theorem damagePlayer_dkeeps (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) :
    DKeeps g (damagePlayer src g pl n cmb) := by
  simp only [damagePlayer]; split
  · simp only [damageWithoutLifeLoss, cdmRec_eq, ReplGame.wbG]
    split <;> exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · exact prim_dkeeps _ _ _

theorem primD_dkeeps (sp : SB.Perm) (src : Nat) (g : Game) (q : Prim) : DKeeps g (primD sp src g q) := by
  cases q with
  | dmg t n =>
    simp only [primD]; split
    · exact DKeeps.refl g
    · have keeps : DKeeps g (damageObject sp src t n g) := by
        have ids := onObj_ids' g t (hitR (witherish sp) (sp.has SB.Flag.deathtouch) n) (hitR_id _ _ _)
        have zt := onObj_zt' g t (hitR (witherish sp) (sp.has SB.Flag.deathtouch) n)
        unfold damageObject damageObjectBook
        refine ⟨ids, zt, ?_, ?_, ?_, ?_⟩
        all_goals split <;> (try split) <;> first | rfl | exact Nat.le_refl _ | exact Nat.le_succ _
      split
      · exact keeps.trans (gainFromDamage_dkeeps _ _ _ _)
      · exact keeps
  | dmgPl pl n cmb =>
    simp only [primD]; split
    · exact DKeeps.refl g
    · have h1 : DKeeps g (if sp.has Flag.infect then
          infectDamagePlayer src g pl n cmb
          else damagePlayer src g pl n cmb) := by
        split
        · unfold infectDamagePlayer; split
          · simp only [infectDamageWithoutPoison, ReplGame.wbG]
            split <;> exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, Nat.le_succ _, rfl, rfl, rfl⟩
        · exact damagePlayer_dkeeps _ _ _ _ _
      have h2 := h1.trans (toxG_dkeeps sp pl cmb _)
      split
      · exact h2.trans (gainFromDamage_dkeeps _ _ _ _)
      · exact h2
  | plus t n => exact prim_dkeeps src g (.plus t n)
  | minus t n => exact prim_dkeeps src g (.minus t n)
  | life pl d => exact prim_dkeeps src g (.life pl d)
  | poison pl n => exact prim_dkeeps src g (.poison pl n)
  | ctr t k n => exact prim_dkeeps src g (.ctr t k n)
  | unctr t k n => exact prim_dkeeps src g (.unctr t k n)
  | heal t n => exact prim_dkeeps src g (.heal t n)
  | loy t n => exact prim_dkeeps src g (.loy t n)

/-- 614.7: a null instruction changes nothing anyway (120.8/119.9) -/
theorem primD_null (sp : SB.Perm) (src : Nat) (g : Game) (q : Prim) (h : nullP q = true) : primD sp src g q = g := by
  cases q <;> simp only [nullP, beq_iff_eq] at h <;> (first | exact absurd h (by decide) | (subst h; simp [primD, prim]))

theorem wbG_dkeeps (tr) (g : Game) : DKeeps g (wbG tr g) := by
  unfold wbG; split
  · exact DKeeps.refl g
  · exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩

theorem primRD_dkeeps (sp pick rs src) (g : Game) (q : Prim) : DKeeps g (primRD sp pick rs src g q) := by
  unfold primRD; split
  · exact DKeeps.refl g
  · split
    · exact wbG_dkeeps _ g
    · exact (wbG_dkeeps _ g).trans (primD_dkeeps _ _ _ _)

theorem foldl_dkeeps {α : Type} (f : Game → α → Game) (hf : ∀ g a, DKeeps g (f g a)) :
    ∀ (l : List α) (g : Game), DKeeps g (l.foldl f g)
  | [], g => DKeeps.refl g
  | a :: l, g => (hf g a).trans (foldl_dkeeps f hf l (f g a))

/-! ## The rules (every source, replacement set, game) -/

/-- 615/614.10: an event replaced by nothing has no results at all (no lifelink, no deathtouch, no counters) -/
theorem rd_prevented (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim)
    (h : (replace pick rs q).1 = none) : primRD sp pick rs src g q = g ∨ primRD sp pick rs src g q = wbG (replTrace pick rs q) g := by
  unfold primRD; rw [h]; split
  · exact .inl rfl
  · exact .inr rfl

/-- 614.1: no applicable replacement: the event is dealt as proposed, with its results -/
theorem rd_none (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim)
    (h : ∀ r ∈ rs, r.applies q = false) : primRD sp pick rs src g q = primD sp src g q := by
  unfold primRD; rw [replace_none_apply pick rs q h, replTrace_none pick rs q h]; split
  · rename_i hn; exact (primD_null sp src g q hn).symm
  · rfl

/-- 122.1c + 615.6: damage to a shielded permanent: one shield counter off, no event, players untouched
(no lifelink gain), whatever keywords the source has -/
theorem rd_shield_inert (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat) (hs : shieldedAt g t = true) :
    (primD sp src g (.dmg t n)).pls = g.pls ∧ (primD sp src g (.dmg t n)).evs = g.evs := by
  simp only [primD]; split
  · exact ⟨rfl, rfl⟩
  · simp [hs, onObj]

/-- 120.3f + 702.15b: lifelink damage to a player proposes a gain of n for its controller -/
theorem rd_lifelink_player (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool)
    (hl : sp.has Flag.lifelink = true) (hn : n ≠ 0) (hv : liveP g pl = true) :
    ∃ g1 : Game, primD sp src g (.dmgPl pl n cmb) = gainFromDamage src g1 sp.ctrl n := by
  simp only [primD, hn, hv, hl, false_or, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]; exact ⟨_, rfl⟩

/-- 120.3f on a dealt (unshielded, present) permanent -/
theorem rd_lifelink_obj (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat)
    (hl : sp.has Flag.lifelink = true) (hn : n ≠ 0) (hp : dmgAt g t = true) (hs : shieldedAt g t = false) :
    ∃ g1 : Game, primD sp src g (.dmg t n) = gainFromDamage src g1 sp.ctrl n := by
  refine ⟨damageObject sp src t n g, ?_⟩
  have hc : ¬(n = 0 ∨ (!dmgAt g t) = true) := by simp [hn, hp]
  simp only [primD]; rw [if_neg hc]; simp only [SB.Perm.has] at hl; simp [hs, hl]

/-- 120.3b + 702.90b: infect damage to a player: life unchanged unless lifelink (then only the gain), poison + n -/
theorem rd_infect_player (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool)
    (hi : sp.has Flag.infect = true) (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0) (ht : toxOf sp = 0) (hv : liveP g pl = true) :
    primD sp src g (.dmgPl pl n cmb) =
      infectDamagePlayer src g pl n cmb := by
  simp only [SB.Perm.has] at hi hl; simp [primD, hn, hi, hl, toxG, ht, hv]

/-- 120.3a: plain (no infect, no lifelink) damage to a player is exactly the old life-loss primitive -/
theorem rd_plain_player (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool)
    (hi : sp.has Flag.infect = false) (hl : sp.has Flag.lifelink = false) (ht : toxOf sp = 0)
    (hb : damageLifeLossBlocked src g pl n = false) :
    primD sp src g (.dmgPl pl n cmb) = prim src g (.dmgPl pl n cmb) := by
  simp only [primD]; split
  · simp_all [prim]
  · simp only [SB.Perm.has] at hi hl; simp [hi, hl, toxG, ht, damagePlayer, hb]

/-- 120.3d + 702.80/702.90c: wither/infect damage to a creature is never marked: damage unchanged, n minus-one counters -/
theorem hurtR_wither (n : Nat) (p : SB.Perm) (hm : marks p = true) :
    (hurtR true n p).damage = p.damage ∧ (hurtR true n p).minus = p.minus + n := by
  simp [hurtR, hm]

/-- 120.3e: without wither/infect, damage is `hurt` exactly as before -/
theorem hurtR_plain (n : Nat) (p : SB.Perm) : hurtR false n p = hurt n p := by simp [hurtR]

/-- 702.2b: deathtouch damage dealt to an unshielded creature marks it for 704.5h -/
theorem hitR_deathtouch (w : Bool) (n : Nat) (p : SB.Perm) (hm : marks p = true) (hs : shielded p = false) :
    (hitR w true n p).dt = true := by
  simp [hitR, hs, hm]

/-- 122.1c: a shielded permanent only loses one shield counter (no damage, counters, dt) -/
theorem hitR_shield (w d : Bool) (n : Nat) (p : SB.Perm) (hs : shielded p = true) :
    hitR w d n p = { p with ctrs := p.ctrs.erase SB.CK.shield } := by
  simp [hitR, hs]

/-- no keywords: hitR is the old `hit` (every earlier theorem about plain damage carries) -/
theorem hitR_plain (n : Nat) (p : SB.Perm) : hitR false false n p = hit n p := by
  simp [hitR, hit, hurtR]

/-- a plain source (no wither/infect/deathtouch/lifelink) deals damage exactly as the old primitive -/
theorem rd_plain_obj (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat)
    (hw : witherish sp = false) (hd : sp.has SB.Flag.deathtouch = false) (hl : sp.has Flag.lifelink = false) :
    primD sp src g (.dmg t n) = prim src g (.dmg t n) := by
  simp only [primD, prim, hl]; split
  · rfl
  · simp only [SB.Perm.has] at hd
    cases hs : shieldedAt g t <;> simp [damageObject, damageObjectBook, hw, hd, hl, hs, hitR_plain, onObj]

example :
    let battle : SB.Perm :=
      { id := 1, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 1,
        creatureOrBattle := true, ctype := 2 ^ SB.CT.battle, battleNS := true, defense := 4 }
    let source := { battle with id := 0, kw := 2 ^ SB.Flag.wither }
    let g : Game := { objs := [{ zone := .battlefield, p := battle }], pls := [], fresh := 2 }
    let result := primD source 0 g (.dmg 1 3)
    (objById result 1).map (fun o => (o.p.defense, o.p.damage, o.p.minus)) =
      some (1, 0, 0) := by decide

end CR.Gm

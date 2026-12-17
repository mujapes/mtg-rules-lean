import CR.AttackTgt
import CR.CovW1_K11
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
import CR.GameValidStackP1
import CR.GameValidStackP2
import CR.ReplStack
-- part 3 of CR.GameValidStack (lines 671-991 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid

theorem activateMana_inv (mab paying) (c : CS) (pl src k : Nat) (h : Inv c) :
    Inv (activateMana mab paying c pl src k) := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only
  have hst : ∀ x ∈ c.ps.s.stack, x ∈ c.ps.s.stack ∨ isSpell x = false := fun x hx => Or.inl hx
  split
  · exact ⟨setTap_valid _ _ _ h.1, tap_inv _ _ _ (setTap_zt _ _ _) (keeps_tap _ _ _) hst h.2.1,
      tokens_zt _ _ (setTap_zt _ _ _) h.2.2⟩
  · exact h

theorem gpass_inv (t abil) (tbl : (Nat × Nat) → EffI) (c : CS) (h : Inv c) :
    Inv { c with ps := gpassPrepared t abil (effOf tbl) c.ps } := by
  show Valid12 (gpassPrepared t abil (effOf tbl) c.ps).s.g ∧ WinOK (gpassPrepared t abil (effOf tbl) c.ps).s ∧
    TokensOnBf (gpassPrepared t abil (effOf tbl) c.ps).s.g
  unfold gpassPrepared; split
  · exact h
  · split
    · exact h
    · exact ⟨resolveTopPrepared_valid abil _ (effOf_valid tbl) _ _ _ h.1,
        resolveTop_ok abil tbl _ _ _ h.1 h.2.1, by
          unfold resolveTopPrepared; split
          · rename_i hs; rename_i hne; simp_all
          · exact window_tokens abil _ _ _⟩

theorem toStack_tokens (g : Game) (o : GO) (hmem : o ∈ g.objs) (hz : o.zone ≠ .battlefield) (hph : o.zone ≠ .phased) (ht : TokensOnBf g) (caster : Option Nat := none) :
    TokensOnBf (toStack g o caster) := by
  intro x hx hxt
  unfold toStack at hx
  simp only [stackMove_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact ht x hx hxt
  · exact absurd (ht o hmem hxt) (fun e => e.elim hz hph)

theorem cast_inv (cost sorc mp) (c : CS) (pl i : Nat) (h : Inv c) : Inv (Gm.cast cost sorc mp c pl i) := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  rename_i o ho
  obtain ⟨hmem, _, hzs, hzb⟩ := findCast_spec _ _ _ _ ho
  split; · exact h
  split; · exact h
  exact ⟨toStack_valid _ _ h.1 (some pl),
    ⟨toStack_valid4 c.ps.s o hzs hmem h.1.2 h.2.1.1 (some pl), toStack_valid5 _ o hmem hzb (findCast_nph _ _ _ _ ho) h.2.2 h.2.1.2.1 (some pl), h.2.1.2.2⟩,
    toStack_tokens _ o hmem hzb (findCast_nph _ _ _ _ ho) h.2.2 (some pl)⟩

/-! ## THE THEOREM -/

theorem move_inv (R : Rules) (m : Move) (c : CS) (h : Inv c) : Inv (m.apply R c) := by
  cases m with
  | cast pl i => exact Move.cast_cases Inv R c pl i h (xsCast_cases Inv R pl c _ (cast_inv _ _ _ c pl i h) (fun l q e => have h' := cast_inv _ _ _ c pl i h; have r := sacAll_inv3 l _ h'.1 h'.2.1 h'.2.2; have r1 := retAll_inv3 q _ r.1 r.2.1 r.2.2; have r2 := exGy_inv3 pl e _ r1.1 r1.2.1 r1.2.2; ⟨r2.1, r2.2.1, r2.2.2⟩))
  | act pl src k cs => exact activate_inv _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_inv _ _ c pl src k h
  | pass => exact gpass_inv _ _ _ c h

/-- From any valid priority state, every sequence of player inputs (legal or not) keeps:
unique ids below the counter, every spell entry on the stack backed by a stack object,
no token on the stack, no waiting trigger that looks like a spell, all tokens on the battlefield. -/
theorem play_inv (R : Rules) : ∀ (ms : List Move) (c : CS), Inv c → Inv (play R ms c)
  | [], c, h => h
  | m :: ms, c, h => play_inv R ms (m.apply R c) (move_inv R m c h)

/-- a new game (cards numbered 0..n-1, counter n, no tokens, empty stack, nothing waiting)
satisfies the full invariant, so `play_inv` applies to every game from its first priority -/
theorem start_inv (c : CS) (hid : c.ps.s.g.objs.map (·.p.id) = List.range c.ps.s.g.objs.length)
    (hf : c.ps.s.g.fresh = c.ps.s.g.objs.length) (hst : c.ps.s.stack = []) (hp : c.ps.s.pend = [])
    (ht : ∀ o ∈ c.ps.s.g.objs, o.token = false) (hn : ∀ o ∈ c.ps.s.g.objs, o.zone ≠ .outside) : Inv c := by
  refine ⟨start_valid _ hid hf, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rw [hst] at hx; cases hx
  · intro o ho; exact ⟨fun _ => ht o ho, hn o ho⟩
  · intro w hw; rw [hp] at hw; cases hw
  · intro o ho hto; rw [ht o ho] at hto; cases hto

theorem new_game_never_invalid (R : Rules) (ms : List Move) (c : CS)
    (hid : c.ps.s.g.objs.map (·.p.id) = List.range c.ps.s.g.objs.length)
    (hf : c.ps.s.g.fresh = c.ps.s.g.objs.length) (hst : c.ps.s.stack = []) (hp : c.ps.s.pend = [])
    (ht : ∀ o ∈ c.ps.s.g.objs, o.token = false) (hn : ∀ o ∈ c.ps.s.g.objs, o.zone ≠ .outside) : Inv (play R ms c) :=
  play_inv R ms c (start_inv c hid hf hst hp ht hn)

/-! ## turn-based actions and attack declaration: per-object edits that keep id, zone, token -/

def Pure (f : GO → GO) : Prop := ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone ∧ (f o).token = o.token

theorem map_inv (f : GO → GO) (hf : Pure f) (s : WG) (h12 : Valid12 s.g) (hw : WinOK s) (ht : TokensOnBf s.g) :
    Valid12 { s.g with objs := s.g.objs.map f } ∧ WinOK { s with g := { s.g with objs := s.g.objs.map f } } ∧
    TokensOnBf { s.g with objs := s.g.objs.map f } := by
  have hi : ({ s.g with objs := s.g.objs.map f } : Game).objs.map (fun o => (o.p.id, o.zone)) =
      s.g.objs.map (fun o => (o.p.id, o.zone)) := by
    simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, (hf o).1, (hf o).2.1]
  have hz : ({ s.g with objs := s.g.objs.map f } : Game).objs.map zt = s.g.objs.map zt := by
    simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, zt, (hf o).2.1, (hf o).2.2]
  refine ⟨transfer _ _ hi rfl h12, ?_, tokens_zt _ _ hz ht⟩
  exact tap_inv s _ s.stack hz (keeps_of_map _ _ hi) (fun x hx => Or.inl hx) hw

theorem untap_pure (ap : Nat) : Pure (untapGO ap) := by
  intro o; unfold untapGO; split <;> (try split) <;> simp [SB.Perm.clrF]

theorem cleanup_pure : Pure clearGO := by
  intro o; unfold clearGO; split <;> simp

theorem tapIds_pure (g : Game) (as : List Nat) :
    Pure (fun o => if onBf o && as.contains o.p.id && !(kw6 g o).testBit SB.Flag.vigil then { o with p := { o.p with tapped := true } } else o) := by
  intro o; dsimp only; split <;> simp

/-! ## full moves: player inputs plus turn-based steps (502.3 untap, 514.2 cleanup, 508.1 attacks) -/

inductive TMove where
  | base (m : Move)
  | untap (ap : Nat)
  | cleanup
  | attack (ap : Nat) (as : List Nat)
  | damage (dealers : List Nat) (asg : List (Nat × Tgt × Nat))
  | check (n active : Nat)

def editG (f : GO → GO) (c : CS) : CS :=
  { c with ps := { c.ps with s := { c.ps.s with g := { c.ps.s.g with objs := c.ps.s.g.objs.map f } } } }

/-- 508.1a: only eligible creatures of the active player become attackers; others are ignored -/
def attackF (ap : Nat) (as : List Nat) (g : Game) : GO → GO :=
  let ok := (as.filter (eligible g ap).contains).filter (fun i => (ReplGame.replG g (.tap i true)).isSome)   -- R8 701.26a: tapping an attacker is an event of the one step
  fun o => if onBf o && ok.contains o.p.id && !(kw6 g o).testBit SB.Flag.vigil then { o with p := { o.p with tapped := true } } else o

theorem attackF_keeps_live_vigilance (ap : Nat) (attacks : List Nat) (g : Game) (o : GO)
    (vigilance : (kw6 g o).testBit SB.Flag.vigil = true) :
    attackF ap attacks g o = o := by
  simp [attackF, vigilance]

def setGame (g : Game) (c : CS) : CS :=
  { c with ps := { c.ps with s := { c.ps.s with g := g } } }

/-- any game edit that keeps (id, zone), token flags and the id counter keeps every invariant -/
theorem setGame_inv (g : Game) (c : CS) (h : Inv c)
    (hi : g.objs.map (fun o => (o.p.id, o.zone)) = c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)))
    (hf : g.fresh = c.ps.s.g.fresh) (hz : g.objs.map zt = c.ps.s.g.objs.map zt) : Inv (setGame g c) := by
  obtain ⟨h12, hw, ht⟩ := h
  exact ⟨transfer _ _ hi hf h12, tap_inv c.ps.s g c.ps.s.stack hz (keeps_of_map _ _ hi) (fun x hx => Or.inl hx) hw,
    tokens_zt _ _ hz ht⟩

/-- An edit can also advance the shared timestamp and identity counter without allocating an object. -/
theorem setGame_inv_of_fresh_le (g : Game) (c : CS) (h : Inv c)
    (hi : g.objs.map (fun o => (o.p.id, o.zone)) = c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)))
    (hf : c.ps.s.g.fresh ≤ g.fresh) (hz : g.objs.map zt = c.ps.s.g.objs.map zt) : Inv (setGame g c) := by
  obtain ⟨h12, hw, ht⟩ := h
  have hvalid : Valid12 { g with fresh := c.ps.s.g.fresh } := transfer _ _ hi rfl h12
  exact ⟨⟨fun o ho => Nat.lt_of_lt_of_le (hvalid.1 o ho) hf, hvalid.2⟩,
    tap_inv c.ps.s g c.ps.s.stack hz (keeps_of_map _ _ hi) (fun x hx => Or.inl hx) hw,
    tokens_zt _ _ hz ht⟩

def TMove.apply (R : Rules) : TMove → CS → CS
  | .base m, c => m.apply R c
  | .untap ap, c => editG (untapGO ap) c
  | .cleanup, c => editG clearGO c
  | .attack ap as, c => editG (attackF ap as c.ps.s.g) c
  | .damage ds asg, c => setGame (damageStep c.ps.s.g ds asg) c
  | .check n active, c => { c with ps := { c.ps with s := siegePriorityWindow R.abil n active c.ps.s } }

theorem editG_inv (f : GO → GO) (hf : Pure f) (c : CS) (h : Inv c) : Inv (editG f c) := by
  obtain ⟨h12, hw, ht⟩ := h
  exact map_inv f hf c.ps.s h12 hw ht

theorem syncSiegePendingObject_pure (s : WG) : Pure (syncSiegePendingObject s) := by
  intro o
  unfold syncSiegePendingObject
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem tmove_inv (R : Rules) (m : TMove) (c : CS) (h : Inv c) : Inv (m.apply R c) := by
  cases m with
  | base m => exact move_inv R m c h
  | untap ap => exact editG_inv _ (untap_pure ap) c h
  | cleanup => exact editG_inv _ cleanup_pure c h
  | attack ap as => exact editG_inv _ (tapIds_pure _ _) c h
  | damage ds asg =>
    exact setGame_inv_of_fresh_le _ c h (runPrims_keeps_ids 0 _ _).1 (runPrims_keeps_ids 0 _ _).2 (runPrims_zt 0 _ _)
  | check n active =>
    let prepared := syncSiegePending c.ps.s
    have hs : Valid12 prepared.g ∧ WinOK prepared ∧ TokensOnBf prepared.g := by
      simpa only [prepared, syncSiegePending, Valid12, Valid₁, Valid₂, WinOK, Valid₄, Valid₅, TokensOnBf]
        using map_inv _ (syncSiegePendingObject_pure c.ps.s) c.ps.s h.1 h.2.1 h.2.2
    have w := window_valid4 R.abil n active prepared hs.2.1
    exact ⟨window_valid R.abil n active prepared hs.1, ⟨w.1, w.2, by
      intro v hv
      have e := (siegePriorityWindow_ready R.abil n active c.ps.s).2
      simp only [TMove.apply, e] at hv
      cases hv⟩, window_tokens R.abil n active _⟩

def tplay (R : Rules) (ms : List TMove) (c : CS) : CS := ms.foldl (fun c m => m.apply R c) c

theorem tplay_inv (R : Rules) : ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplay R ms c)
  | [], c, h => h
  | m :: ms, c, h => tplay_inv R ms (m.apply R c) (tmove_inv R m c h)

/-! ## 701.6 countering a spell: its entries leave the stack, its card goes to the graveyard as a new object -/

/-- 112.4 (R18): effects that changed a permanent spell's characteristics follow it onto the battlefield:
entries of the object t move to the new id n -/
def rekey {β} (t n : Nat) (l : List (Nat × β)) : List (Nat × β) := l.map fun e => if e.1 = t then (n, e.2) else e

/-- 614.12 (R27): the entry modification touches only tapped and the +1/+1 counters -/
theorem entO_id (g : Game) (o : GO) (z : Zone) (p : SB.Perm) : (entO g o z p).id = p.id := by
  unfold entO; split
  · rfl
  · unfold nrmP; split <;> rfl

theorem entO_attached (g : Game) (o : GO) (z : Zone) (p : SB.Perm) : (entO g o z p).attached = p.attached := by
  unfold entO; split
  · rfl
  · unfold nrmP; split <;> rfl

theorem entO_ctrl (g : Game) (o : GO) (z : Zone) (p : SB.Perm) : (entO g o z p).ctrl = p.ctrl := by
  unfold entO; split
  · rfl
  · unfold nrmP; split <;> rfl

/-- The resolving-spell entry hook changes tapped status, counters, and the
remembered default controller. -/
theorem entS_frame (g : Game) (o : GO) (z : Zone) (p : SB.Perm) :
    ∃ t l c r b, entS g o z p = { p with tapped := t, loyalty := l, ctrs := c, lore := r, bctl := b } := by
  unfold entS; split
  · exact ⟨_, _, _, _, _, rfl⟩
  · exact ⟨p.tapped, p.loyalty, p.ctrs, p.lore, p.bctl, rfl⟩

@[simp] theorem entS_id (g : Game) (o : GO) (z : Zone) (p : SB.Perm) : (entS g o z p).id = p.id := by
  unfold entS; split <;> rfl
@[simp] theorem entS_attached (g : Game) (o : GO) (z : Zone) (p : SB.Perm) : (entS g o z p).attached = p.attached := by
  unfold entS; split <;> rfl
@[simp] theorem entS_ctrl (g : Game) (o : GO) (z : Zone) (p : SB.Perm) : (entS g o z p).ctrl = p.ctrl := by
  unfold entS; split <;> rfl

/-- A default entry hook leaves the permanent unchanged when the
original controller record is already present. -/
@[simp] theorem entS_default (g : Game) (o : GO) (z : Zone) (p : SB.Perm)
    (h : EntR.allH g.altp g.phyl g.ext o p = p)
    (hc : o.zone = .stack → o.p.bctl = p.bctl) : entS g o z p = p := by
  by_cases hs : o.zone = .stack
  · simp [entS, Game.entH, h, hs, hc hs]
  · simp [entS, Game.entH, h, hs]

@[simp] theorem entJA_default (g : Game) (o : GO) (z : Zone) (n : Nat)
    (h : EntR.sneakTgtV g.ext o.p.id = none) : entJA g o z n = [] := by
  unfold entJA; split <;> simp [Game.entJ, h]

/-- R56: ext 20 rows [t] (impending paid, written at cast by Rules.castExt) move to the new id n; other slots kept -/
def rkX (t n : Nat) (x : Nat → List (List Int)) : Nat → List (List Int) :=
  fun s => if s = 20 then (x 20).map (fun r => if r = [Int.ofNat t] then [Int.ofNat n] else r) else x s

@[simp] theorem rkX_ne (t n : Nat) (x : Nat → List (List Int)) (s : Nat) (h : s ≠ 20) : rkX t n x s = x s := by simp [rkX, h]

/-- 400.7c: a prevention row naming the resolving spell as its damage
source names the resulting permanent. Row order and remaining amounts stay
the same. Ordinary replacements and recipient filters are untouched. -/
def rekeySpellShield (spell permanent : Nat) (row : List Int) : List Int :=
  match row with
  | origin :: self :: pattern :: recipient :: source :: quality :: action :: amount :: extra :: expiry :: once :: tail =>
    if source == (spell : Int) && ([0, 1, 10, 17, 18] : List Int).contains pattern &&
      (action == 0 || action == 1) then
      [origin, self, pattern, recipient, (permanent : Int), quality, action, amount, extra, expiry, once] ++ tail
    else row
  | _ => row

example : rekeySpellShield 3 7 [-1, 0, 0, 8, 3, -1, 1, 2, 0, -1, 0, 4] =
    [-1, 0, 0, 8, 7, -1, 1, 2, 0, -1, 0, 4] := by decide

def carrySpellPrevention (spell permanent : Nat) (ext : Nat → List (List Int)) (tag : Nat) : List (List Int) :=
  if tag = ReplGame.rTag then (ext tag).map (rekeySpellShield spell permanent) else ext tag

@[simp] theorem carrySpellPrevention_other (spell permanent tag : Nat) (ext : Nat → List (List Int))
    (other : tag ≠ ReplGame.rTag) : carrySpellPrevention spell permanent ext tag = ext tag := by
  simp [carrySpellPrevention, other]

def resolvingAbilityGrantTag : Nat := 195

/-- Card data for a battlefield ability granted with permission to cast
a permanent spell. The timestamp and expiry belong to the grant. -/
structure ResolvingAbilityGrant where
  template : Nat
  ability : Nat
  timestamp : Nat
  expiry : Int := -1

def withResolvingAbilityGrants (R : Rules)
    (grants : Nat → Option Nat → List ResolvingAbilityGrant) : Rules :=
  { R with castExt := fun name alternative spell =>
      R.castExt name alternative spell ++ (grants name alternative).map fun grant =>
        (resolvingAbilityGrantTag, [(spell : Int), grant.template, grant.ability,
          grant.timestamp, grant.expiry]) }

/-- 400.7b and 611.3d: translate the spell’s registered grants into
layer-six rows targeted at the resulting permanent. -/
def carryResolvingAbilities (spell permanent : Nat) (ext : Nat → List (List Int))
    (tag : Nat) : List (List Int) :=
  if tag = lsTag then ext tag ++ (ext resolvingAbilityGrantTag).filterMap (fun row =>
    match row with
    | [id, template, ability, timestamp, expiry] =>
      if id == (spell : Int) then some [(permanent : Int), abRk, 0, template, timestamp, expiry, ability]
      else none
    | _ => none)
  else ext tag

@[simp] theorem carryResolvingAbilities_other (spell permanent tag : Nat)
    (ext : Nat → List (List Int)) (other : tag ≠ lsTag) :
    carryResolvingAbilities spell permanent ext tag = ext tag := by
  simp [carryResolvingAbilities, other]

def stackMoveEvents (spell next : Nat) (z : Zone) (original : GO) (entering : SB.Perm) : List Event :=
  [.zone spell next .stack z] ++
    if z == .battlefield && original.lay == Lay.split && !entering.nonperm then
      (if entering.des.contains roomLeftUnlocked then [.ext 7095 [next, 0]] else []) ++
        (if entering.des.contains roomRightUnlocked then [.ext 7095 [next, 1]] else [])
    else []

theorem stack_move_has_zone (spell next : Nat) (z : Zone) (original : GO) (entering : SB.Perm) :
    .zone spell next .stack z ∈ stackMoveEvents spell next z original entering := by
  simp [stackMoveEvents]

/-- Rows contain the spell ID and the ability index of a delayed trigger
created by an alternative cost when the spell becomes a permanent. -/
def resolvingDelayTag : Nat := 187

def resolvingEntryDelays (g : Game) (spell : GO) (destination : Zone) (birth : Nat) : List DT :=
  if destination != .battlefield then [] else
    let caster := (g.evs.reverse.findSome? fun
      | .cast id _ player => if id = spell.p.id then some player else none
      | _ => none).getD spell.p.ctrl
    (g.ext resolvingDelayTag).filterMap fun
      | [id, ability] =>
        if id == (spell.p.id : Int) && ability ≥ 0 then
          some {
            ctrl := caster, src := g.fresh, k := ability.toNat
            dur := .once, ref := some (g.fresh, .battlefield), born := birth, tag := g.cleanups
            pat := fun event => match event with
              | .begin 10 _ => true -- end step
              | _ => false }
        else none
      | _ => none

/-- 113.6g: printed restrictions are keyed by the spell's current name.
Rows use [name, operation], where 0 is countering and 1 is copying. -/
def stackRestrictionTag : Nat := 101

/-- An eligible face-up spell's profile is retained when it leaves the
stack so a triggered copy instruction can refer to the old spell. -/
def rememberStackProfile (g : Game) (o : GO) : List GO :=
  if downNow g o.p.id || (g.ext stackRestrictionTag).contains [(o.p.name : Int), 1] then
    g.stackLki
  else o :: g.stackLki

/-- An entering copy carries both the copied inset and the printed
permanent profile to restore when it changes zones. -/
def stackEntryCopy (g : Game) (o : GO) (z : Zone) (original : SB.Perm) :
    Option (SB.Perm × CopiedInset) := do
  if z != .battlefield || g.entCp o == 0 then none
  else
    let source ← objById g (g.entCp o - 1)
    let (layout, profile) := CR.CovW1_K11.insetNow g source
    some (original, ⟨g.fresh, layout, profile⟩)

/-- The new card or permanent produced by a spell leaving the stack. -/
abbrev stackMovedCard (g : Game) (o : GO) (z : Zone) : GO :=
  let original := entS g o z (entO g o z
    ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o z, ts := g.fresh }).reborn)
  let copyEntry := stackEntryCopy g o z original
  { o with
    zone := z
    token := o.token || (o.copy && z == .battlefield)
    p := entCopyZ g o z original
    cvo := (copyEntry.map Prod.fst).or o.cvo
    copiedInset := (copyEntry.map Prod.snd).or o.copiedInset }

def moveStackObj (g : Game) (t : Nat) (z : Zone) : Game :=
  match g.objs.find? (fun o => o.p.id == t && o.zone == .stack) with
  | none => g
  | some o =>
    let card := stackMovedCard g o z
    let entering := card.p
    let event := Event.zone t g.fresh .stack z
    let events := g.evs ++ stackMoveEvents t g.fresh z o entering
    let moved : Game := { g with
      objs := g.objs.filter (fun x => x.p.id != t) ++ [card]
      fresh := g.fresh + 1
      stackLki := rememberStackProfile g o
      down := if z = .battlefield then rekey t g.fresh g.down else g.down
      dkwp := if z = .battlefield then rekey t g.fresh g.dkwp else g.dkwp
      tback := entTb g o g.fresh
      joinAtk := g.joinAtk ++ entJA g o z g.fresh
      evs := events
      dnew := g.dnew ++ resolvingEntryDelays g o z events.length
      links := if z = .battlefield then Linked.carryCastExile g.links t g.fresh else g.links
      ext := if z = .battlefield then battlefieldEntryExt entering g.cleanups (carrySpellPrevention t g.fresh (carryResolvingAbilities t g.fresh (rkX t g.fresh g.ext)))
        else if z = .graveyard then descentExt g.tbase g.cleanups g.ext [card] [event]
        else g.ext
      ctleffs := if z = .battlefield then
        g.ctleffs ++ rekey t g.fresh (g.ctleffs.filter (·.1 == t)) else g.ctleffs
      teffs := if z = .battlefield then rekey t g.fresh g.teffs else g.teffs
      pteffs := if z = .battlefield then rekey t g.fresh g.pteffs else g.pteffs }
    StickerClock.renewSelected (fun o => o.p.id == t && o.zone == .stack) z g moved

/-- 608.3g: create the delayed trigger in the same transition as
battlefield entry. A prevented entry creates none. -/
theorem resolving_spell_delays (g : Game) (t : Nat) (z : Zone) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == t && x.zone == .stack) = some o) :
    (moveStackObj g t z).dnew =
      g.dnew ++ resolvingEntryDelays g o z (moveStackObj g t z).evs.length := by
  simp [moveStackObj, found, StickerClock.renewSelected, StickerClock.renewMoved]

theorem no_resolving_delay_off_battlefield (g : Game) (t : Nat) (z : Zone)
    (notBattlefield : z ≠ .battlefield) : (moveStackObj g t z).dnew = g.dnew := by
  cases found : g.objs.find? (fun x => x.p.id == t && x.zone == .stack) with
  | none => simp [moveStackObj, found]
  | some o => simp [resolving_spell_delays g t z o found, resolvingEntryDelays, notBattlefield]

private def delayedEntryExample : Game :=
  let spell : SB.Perm :=
    { id := 1, ctrl := 1, tough := 2, damage := 0, dt := false, legend := false, name := 1 }
  { objs := [{ zone := .stack, p := spell }]
    pls := [], fresh := 2, evs := [.cast 1 1 0]
    ext := fun tag => if tag = resolvingDelayTag then [[1, 7]] else [] }

example :
    let g := moveStackObj delayedEntryExample 1 .battlefield
    g.dnew.map (fun d => (d.ctrl, d.src, d.k, d.ref == some (2, .battlefield), d.pat (.begin 10 1))) =
      [(0, 2, 7, true, true)] := by decide

example : (moveStackObj delayedEntryExample 1 .graveyard).dnew.isEmpty = true := by decide

/-- 708.4: the permanent gets the face and keyword profiles of the
face-down spell even though the zone change allocates a new identity. -/
theorem resolving_spell_face_profile (g : Game) (t : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == t && x.zone == .stack) = some o) :
    (moveStackObj g t .battlefield).down = rekey t g.fresh g.down ∧
    (moveStackObj g t .battlefield).dkwp = rekey t g.fresh g.dkwp := by
  simp [moveStackObj, found, StickerClock.renewSelected, StickerClock.renewMoved]

theorem resolving_spell_prevention (g : Game) (t : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == t && x.zone == .stack) = some o) :
    (moveStackObj g t .battlefield).ext ReplGame.rTag =
      (g.ext ReplGame.rTag).map (rekeySpellShield t g.fresh) := by
  unfold moveStackObj
  rw [found]
  simp only [if_true, ↓reduceIte]
  rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]
  simp [battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, entryCounterExt, carrySpellPrevention, carryResolvingAbilities, lsTag, ReplGame.rTag, counterStampTag, rkX]

/-- Every counter kind on the resolving permanent has an entry timestamp record. -/
theorem resolving_spell_counter_stamps (g : Game) (t : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == t && x.zone == .stack) = some o) :
    ∃ permanent ∈ (moveStackObj g t .battlefield).objs, permanent.p.id = g.fresh ∧
      ∀ key ∈ entryCounterKinds permanent.p,
        [Int.ofNat g.fresh, key, Int.ofNat g.fresh] ∈
          (moveStackObj g t .battlefield).ext counterStampTag := by
  unfold moveStackObj
  rw [found]
  simp only [if_true, ↓reduceIte]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_⟩
  · simp [entS_id, entO_id]
  · intro key hasCounter
    rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]
    have recorded := entryCounterExt_record _ (carrySpellPrevention t g.fresh (carryResolvingAbilities t g.fresh (rkX t g.fresh g.ext))) key hasCounter
    simpa [entS, entO, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF,
      battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, carrySpellPrevention, carryResolvingAbilities, lsTag, ReplGame.rTag, counterStampTag] using recorded

/-- 110.2b: the permanent enters under the current spell controller
while keeping the spell's pre-control-change controller as its default. -/
theorem resolving_spell_controllers (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun x => x.p.id == t && x.zone == .stack) = some o) :
    (∃ permanent ∈ (moveStackObj g t .battlefield).objs,
      permanent.p.id = g.fresh ∧ permanent.p.ctrl = o.p.ctrl ∧ baseCtl permanent = baseCtl o) ∧
    (moveStackObj g t .battlefield).ctleffs =
      g.ctleffs ++ rekey t g.fresh (g.ctleffs.filter (·.1 == t)) := by
  have hz : o.zone = .stack := by
    have h := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  unfold moveStackObj
  rw [hf]
  refine ⟨⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_, ?_⟩, rfl⟩
  · simp [entS, entO_id]
  · simp [entS, entO_ctrl, entCtl, zctl, hz]
  · simp [baseCtl, entS, entO_ctrl, entCtl, zctl, hz]

theorem moveStackObj_ctl_keeps (g : Game) (t : Nat) (z : Zone) :
    ∀ row ∈ g.ctleffs, row ∈ (moveStackObj g t z).ctleffs := by
  intro row h
  unfold moveStackObj
  split
  · exact h
  · split
    · exact List.mem_append_left _ h
    · exact h

/-- 702.34a/702.133a/702.180a (R35, GAPS 344): a spell cast under a graveyard permission that says
"exile it instead if it would leave the stack" (row [id] in Game.ext 11, written by the loop as it was
cast: GameValidAllP4.gyMark) goes to exile wherever else it would go (614.1a replacement) -/
def exZ (g : Game) (t : Nat) (z : Zone) : Zone := if (g.ext 11).any (· == [Int.ofNat t]) then .exile else z

theorem exZ_ne_stack (g : Game) (t : Nat) (z : Zone) (h : z ≠ .stack) : exZ g t z ≠ .stack := by
  unfold exZ; split
  · decide
  · exact h

theorem exZ_ne_outside (g : Game) (t : Nat) (z : Zone) (h : z ≠ .outside) : exZ g t z ≠ .outside := by
  unfold exZ; split
  · decide
  · exact h

/-- without the row, the spell goes where it would go -/
theorem exZ_plain (g : Game) (t : Nat) (z : Zone) (h : (g.ext 11).any (· == [Int.ofNat t]) = false) : exZ g t z = z := by
  unfold exZ; rw [h]; rfl

/-- the move of a spell object off the stack as written (no replacement step): the target of the bridge -/
def leaveRaw (s : WG) (t : Nat) (z : Zone) : WG :=
  { s with stack := s.stack.filter (fun y => !(isSpell y && y.1 == t)), g := moveStackObj s.g t z }

/-- the game the spell's move runs on: the rows that applied written back, the rows' entry modifications
on the entry hooks (ReplStack) -/
def lsS (s : WG) (t : Nat) (z : Zone) : WG :=
  { s with g := ReplStack.hookG (ReplStack.outG s.g t (exZ s.g t z)) t (ReplStack.outZ s.g t (exZ s.g t z)).2 }

/-- where the spell goes after the game's rows (614.6) -/
def lsZ (s : WG) (t : Nat) (z : Zone) : Zone := (ReplStack.outZ s.g t (exZ s.g t z)).1

/-- a spell object leaves the stack to zone z (608.2n resolved, 701.6 countered), or to exile if it was
cast under an "exile it instead" permission (R35). Core item 2 (614.6 / 614.12 / 616.1b): the move is an
event of the one replacement step on the game's rows (ReplStack.outZ): it goes where the rows say, enters
the battlefield as the rows say (tapped, +1/+1 counters through the entry machinery entO; control as a
layer-2 row), and the rows that applied write back (ReplStack.outG) -/
def leaveStack (s : WG) (t : Nat) (z : Zone) : WG :=
  { leaveRaw (lsS s t z) t (lsZ s t z) with
    g := ReplStack.finishLeave s.g t (exZ s.g t z) (ReplStack.outZ s.g t (exZ s.g t z)).2
      (leaveRaw (lsS s t z) t (lsZ s t z)).g }

/-- leaveStack is the move as written on the hooked game, then only the entry hooks and the extension store
change -/
theorem leaveStack_eq (s : WG) (t : Nat) (z : Zone) : ∃ e,
    leaveStack s t z = { leaveRaw (lsS s t z) t (lsZ s t z) with
      g := { (leaveRaw (lsS s t z) t (lsZ s t z)).g with ext := e } } := by
  obtain ⟨e, he, _⟩ := ReplStack.finishLeave_extOnly s.g t (exZ s.g t z)
    (ReplStack.outZ s.g t (exZ s.g t z)).2 (leaveRaw (lsS s t z) t (lsZ s t z)).g
  exact ⟨e, by unfold leaveStack; rw [he]⟩

theorem lsZ_ne_stack (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) : lsZ s t z ≠ .stack :=
  ReplStack.outZ_ne_stack s.g t (exZ s.g t z) (exZ_ne_stack _ _ _ hz0)

theorem lsZ_ok (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (hzo : z ≠ .outside) : lsZ s t z ≠ .stack ∧ lsZ s t z ≠ .outside :=
  ReplStack.outZ_ok s.g t (exZ s.g t z) (exZ_ne_stack _ _ _ hz0) (exZ_ne_outside _ _ _ hzo)


def stackRestricted (g : Game) (id operation : Nat) : Bool :=
  g.objs.any (fun o => o.p.id == id && o.zone == .stack &&
    (g.ext stackRestrictionTag).contains [(o.p.name : Int), (operation : Int)])

theorem stackRestricted_iff (g : Game) (id operation : Nat) :
    stackRestricted g id operation = true ↔
      ∃ o ∈ g.objs, o.p.id = id ∧ o.zone = .stack ∧
        [(o.p.name : Int), (operation : Int)] ∈ g.ext stackRestrictionTag := by
  simp [stackRestricted, List.any_eq_true, beq_iff_eq, and_assoc]

/-- 701.6a + 603.10e (R24): countering a spell on the stack also emits the `countered` event (looked back at, GameTrig.looksBack); nothing on the stack under t: no event -/
def counterWG (s : WG) (t : Nat) : WG :=
  if stackRestricted s.g t 0 then s
  else if s.g.objs.any (fun o => o.p.id == t && o.zone == .stack) then
    { leaveStack s t .graveyard with g := { (leaveStack s t .graveyard).g with evs := (leaveStack s t .graveyard).g.evs ++ [.countered t] } }
  else leaveStack s t .graveyard

theorem leaveRaw_inv (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (hzo : z ≠ .outside) (h12 : Valid12 s.g) (hw : WinOK s) :
    Valid12 (leaveRaw s t z).g ∧ WinOK (leaveRaw s t z) := by
  unfold leaveRaw moveStackObj
  split
  · refine ⟨h12, ⟨?_, hw.2.1, hw.2.2⟩⟩
    intro x hx hs; exact hw.1 x (List.mem_filter.mp hx).1 hs
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨?_, ⟨?_, ?_, hw.2.2⟩⟩
    · apply renewSelected_valid
      exact freshMove _ _ _ _ (((entCopyZ_id _ _ _ _).trans (entS_id _ _ _ _)).trans
        (entO_id _ _ _ _)) h12.1 h12.2
    · intro x hx hs
      simp only [List.mem_filter, hs, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
      obtain ⟨o', ho', hid, hz⟩ := hw.1 x hx.1 hs
      exact ⟨o', survive _ _ _ o' ho' (by rw [hid]; exact hx.2), hid, hz⟩
    · intro x hx
      simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hx
      rcases hx with ⟨hx, _⟩ | rfl
      · exact hw.2.1 x hx
      · exact ⟨fun hz => absurd hz hz0, hzo⟩

theorem leave_inv (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (hzo : z ≠ .outside) (h12 : Valid12 s.g) (hw : WinOK s) :
    Valid12 (leaveStack s t z).g ∧ WinOK (leaveStack s t z) := by
  have hz := ReplStack.outZ_ok s.g t (exZ s.g t z) (exZ_ne_stack _ _ _ hz0) (exZ_ne_outside _ _ _ hzo)
  have r := leaveRaw_inv (lsS s t z) t _ hz.1 hz.2 h12 hw
  obtain ⟨e, he⟩ := leaveStack_eq s t z
  rw [he]; exact r

theorem moveStackObj_hooks (g : Game) (t : Nat) (z : Zone) : (moveStackObj g t z).ext 91 = g.ext 91 := by
  unfold moveStackObj; split
  · rfl
  · dsimp only
    rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]
    split <;> (try split) <;> simp [battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, entryCounterExt, rkX, counterStampTag, descentExt, descentTag, carrySpellPrevention, carryResolvingAbilities, lsTag, ReplGame.rTag]

/-- BRIDGE (614.1): when no row of the game applies to the spell's move, it leaves exactly as written -/
theorem leaveStack_norow (s : WG) (t : Nat) (z : Zone)
    (h : ∀ r ∈ ReplGame.rows s.g, r.applies (.move t .stack (exZ s.g t z) {}) = false)
    (intrinsic : ReplGame.attractionInactive s.g (.move t .stack (exZ s.g t z) {}) = true) :
    leaveStack s t z = leaveRaw s t (exZ s.g t z) := by
  obtain ⟨h1, h2⟩ := ReplStack.outZ_none _ _ _ h intrinsic
  unfold leaveStack lsS lsZ; rw [h1, h2]; simp only [ReplStack.hookG_nil]
  have idle := (ReplGame.idleReplacements s.g (.move t .stack (exZ s.g t z) {}) h intrinsic).2
  rw [ReplStack.finishLeave_idle _ _ _ _ _ idle,
    ReplStack.fin_nil _ _ (by unfold leaveRaw; exact moveStackObj_hooks _ _ _)]

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let card : GO :=
    { zone := .stack, owner := 1, p :=
      { id := 2, ctrl := 0, name := 19, tough := 0, damage := 0, dt := false,
        legend := false, creatureOrBattle := false, ctype := 2 ^ SB.CT.artifact } }
  let g : Game :=
    { objs := [card], pls := [player, player], fresh := 3,
      ext := fun tag => if tag == ReplGame.astrotoriumBackTag then [[2]] else [] }
  let s : WG := { g, stack := [(2, 0)] }
  let result := counterWG s 2
  let blocked :=
    { g with ext := fun tag =>
      if tag == ReplGame.rTag then [[-1, 0, 19, 2, -1, Int.ofNat card.p.ctype, 11, 0, 0, -1, 0]]
      else g.ext tag }
  let fallback := leaveStack { s with g := blocked } 2 .battlefield
  result.stack.isEmpty && (objById result.g 3).any (fun found => found.zone == .command) &&
    result.g.ext ReplGame.attractionJunkyardTag == [[1, 3]] &&
    ((leaveStack s 2 .command).g.ext ReplGame.attractionJunkyardTag).isEmpty &&
    fallback.g.ext ReplGame.attractionJunkyardTag == [[1, 3]]

theorem counter_inv (s : WG) (t : Nat) (h12 : Valid12 s.g) (hw : WinOK s) :
    Valid12 (counterWG s t).g ∧ WinOK (counterWG s t) :=
  by have h := leave_inv s t .graveyard (by decide) (by decide) h12 hw
     unfold counterWG; split
     · exact ⟨h12, hw⟩
     · split <;> exact h

/-! ## resolution with stack-level effects: any WG effect that keeps the invariants is safe -/

def T3 (s : WG) : Prop := Valid12 s.g ∧ WinOK s ∧ TokensOnBf s.g

def T2 (s : WG) : Prop := Valid12 s.g ∧ WinOK s

theorem resolveTop_T3 (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, T2 s → T2 (eff x s))
    (n active : Nat) (s : WG) (h : T3 s) : T3 (resolveTopPrepared abil eff n active s) := by
  unfold resolveTopPrepared; split
  · exact h
  · rename_i x rest hst
    have hr : T2 { s with stack := rest } := by
      refine ⟨h.1, ⟨?_, h.2.1.2.1, h.2.1.2.2⟩⟩
      intro y hy hs; exact h.2.1.1 y (by rw [hst]; exact List.mem_cons_of_mem _ hy) hs
    have he := hE x _ hr
    have w := window_valid4 abil n active _ he.2
    refine ⟨window_valid abil n active _ he.1, ⟨w.1, w.2, ?_⟩, window_tokens abil n active _⟩
    intro v hv
    have e : (window (wsys abil) n active (eff x { s with stack := rest })).pend = [] :=
      (game_window_ready abil n active (eff x { s with stack := rest })).2
    rw [e] at hv; cases hv

theorem gpass_T3 (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, T2 s → T2 (eff x s)) (c : CS) (h : Inv c) :
    Inv { c with ps := gpassPrepared t abil eff c.ps } := by
  show T3 (gpassPrepared t abil eff c.ps).s
  unfold gpassPrepared; split
  · exact h
  · split
    · exact h
    · exact resolveTop_T3 abil eff hE _ _ _ h

/-- a resolving entry: its effect-language part, then (optionally) counter a spell (701.6) -/
def effC (tbl : (Nat × Nat) → EffI × Option Nat) : (Nat × Nat) → WG → WG := fun x s =>
  let s' := effOf (fun y => (tbl y).1) x s
  match (tbl x).2 with
  | none => s'
  | some t => counterWG s' t

theorem effOf_T2 (tbl : (Nat × Nat) → EffI) (x) (s : WG) (h : T2 s) : T2 (effOf tbl x s) := by
  refine ⟨(tbl x).valid s.g h.1, ⟨?_, EffI.valid5 _ _ h.2.2.1, h.2.2.2⟩⟩
  intro y hy hs
  obtain ⟨o, ho, hid, hz⟩ := h.2.1 y hy hs
  obtain ⟨o', ho', hid', hz'⟩ := EffI.keeps (tbl x) s.g h.1 o ho hz
  exact ⟨o', ho', hid'.trans hid, hz'⟩

theorem effC_T2 (tbl : (Nat × Nat) → EffI × Option Nat) : ∀ x s, T2 s → T2 (effC tbl x s) := by
  intro x s h
  have h1 := effOf_T2 (fun y => (tbl y).1) x s h
  unfold effC; split
  · exact h1
  · exact counter_inv _ _ h1.1 h1.2

/-- full game with counterspells: R's card effects plus a per-entry counter target `ctr` -/
def TMove.applyC (R : Rules) (ctr : (Nat × Nat) → Option Nat) : TMove → CS → CS
  | .base .pass, c => { c with ps := gpassPrepared R.table R.abil (effC (fun x => (R.eff x, ctr x))) c.ps }
  | m, c => m.apply R c

def tplayC (R : Rules) (ctr : (Nat × Nat) → Option Nat) (ms : List TMove) (c : CS) : CS := ms.foldl (fun c m => m.applyC R ctr c) c

/-- THEOREM: with counterspells, combat, turn steps and SBAs, no input sequence breaks any invariant -/
theorem tplayC_inv (R : Rules) (ctr) : ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplayC R ctr ms c)
  | [], c, h => h
  | m :: ms, c, h => by
    show Inv (tplayC R ctr ms (m.applyC R ctr c))
    apply tplayC_inv R ctr ms
    unfold TMove.applyC; split
    · exact gpass_T3 _ _ _ (effC_T2 _) c h
    · exact tmove_inv R _ c h

/-! ## 707.10 copying a spell: a new non-token object on the stack with a fresh id, and its own entry -/

/-- controller of the object with id i (the resolving spell or the source of the resolving ability) -/
def ctlOf (g : Game) (i : Nat) : Option Nat := (g.objs.find? fun o => o.p.id == i).map (·.p.ctrl)

/-- A face-down spell offers its nameless creature profile, including
any keywords supplied by that profile, as its copiable values. -/
def spellCopyValues (g : Game) (o : GO) : SB.Perm :=
  if downNow g o.p.id then
    let face := fdP g o.p.id o.p
    { face with
      ctype := 2 ^ SB.CT.creature, tyP := some (2 ^ SB.CT.creature, true, []),
      aura := false, role := false, siege := false, battleNS := false, pw := false,
      sagaFinal := none, loyP := none, defP := none, loyalty := 0, defense := 0, lore := 0,
      reconf := false, sup := 0, pk := none }
  else o.p

/-- A copy receives the spell's copiable values. Commander designation belongs to the original card. -/
def spellCopyObject (s : WG) (c : Option Nat) (o : GO) : GO :=
  { o with
    token := false, copy := true, cmdr := none, owner := c.getD o.p.ctrl,
    nrm := if downNow s.g o.p.id then none else o.nrm,
    alt := if downNow s.g o.p.id then [] else o.alt,
    lay := if downNow s.g o.p.id then 0 else o.lay,
    p := { spellCopyValues s.g o with id := s.g.fresh, ctrl := c.getD o.p.ctrl, bctl := none, des := [] } }

theorem spellCopyObject_owner (s : WG) (c : Option Nat) (o : GO) :
    (spellCopyObject s c o).owner = (spellCopyObject s c o).p.ctrl := rfl

/-- 707.10: a copy of a copy keeps the original announced choices.
Target edits are frozen at this copy's creation and rekeyed to the new id. -/
def spellCopyOrigin (s : WG) (source : Nat) : SpellCopyOrigin :=
  let inherited := s.spellCopies.lookup source
  let current := (s.g.ext 52).filter (fun row => row.head? == some (source : Int))
  { original := (inherited.map (·.original)).getD source
    newTargets := inherited.bind (·.newTargets)
    targetChanges := (((inherited.map (·.targetChanges)).getD []) ++ current).map fun row =>
      (s.g.fresh : Int) :: row.drop 1 }

def evokePaidTag : Nat := 143

/-- Re-key the announced X, mode, and evoke payment for readers that operate on the
Game alone. No cast events are emitted. -/
def copySpellCastExt (g : Game) (source : Nat) : Nat → List (List Int) := fun tag =>
  if tag == 55 || tag == evokePaidTag then
    let original := (g.ext tag).find? (fun row => row.head? == some (source : Int))
    (g.ext tag) ++ (original.map (fun row => (g.fresh : Int) :: row.drop 1)).toList
  else if tag = resolvingDelayTag then
    g.ext tag ++ ((g.ext tag).filter (fun row => row.head? == some (source : Int))).map
      (fun row => (g.fresh : Int) :: row.drop 1)
  else if tag = faceDownSpellCopyTag ∧ spellUsesFaceDownProfile g source = true then
    g.ext tag ++ [[Int.ofNat g.fresh]]
  else g.ext tag

theorem copySpellCastExt_delay (g : Game) (source ability : Nat)
    (recorded : [(source : Int), (ability : Int)] ∈ g.ext resolvingDelayTag) :
    [(g.fresh : Int), (ability : Int)] ∈ copySpellCastExt g source resolvingDelayTag := by
  simp only [copySpellCastExt, resolvingDelayTag, evokePaidTag, ↓reduceIte]
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨recorded, by simp⟩, rfl⟩

/-- Triggered instructions can use the source's latest stack profile.
Ordinary copy effects search only for a spell currently on the stack. -/
def copySource (g : Game) (source : Nat) (lastKnown : Bool) : Option GO :=
  let isSource := fun o : GO => o.p.id == source && o.zone == .stack
  let live := g.objs.find? isSource
  if lastKnown && live.isNone then g.stackLki.find? isSource else live

@[simp] theorem copySource_live (g : Game) (source : Nat) :
    copySource g source false = g.objs.find? (fun o => o.p.id == source && o.zone == .stack) :=
  rfl

theorem copySource_saved (g : Game) (source : Nat) (o : GO)
    (absent : g.objs.find? (fun candidate => candidate.p.id == source && candidate.zone == .stack) = none)
    (saved : g.stackLki.find? (fun candidate => candidate.p.id == source && candidate.zone == .stack) = some o) :
    copySource g source true = some o := by
  simp [copySource, absent, saved]

theorem copySource_stack (g : Game) (source : Nat) (lastKnown : Bool)
    (o : GO) (found : copySource g source lastKnown = some o) : o.zone = .stack := by
  dsimp only [copySource] at found
  split at found
  all_goals
    have matched := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    exact matched.2

/-- 707.10: the copy is controlled (and owned) by the player who put it on the stack: `c`, the controller
of the copying spell/ability (falls back to the original's if that is unknown) -/
def copyWG (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : WG :=
  if stackRestricted s.g t 1 then s
  else match copySource s.g t lastKnown with
  | none => s
  | some o =>
    { s with g := { s.g with objs := s.g.objs ++ [spellCopyObject s c o],
                             fresh := s.g.fresh + 1, ext := copySpellCastExt s.g t },
             stack := (s.g.fresh, 0) :: s.stack
             spellCopies := (s.g.fresh, spellCopyOrigin s t) :: s.spellCopies }

/-- A triggered copy may recover an eligible archived spell while the live
stack lookup is empty. The new copy is a separate top stack entry. -/
theorem copyWG_lastKnown_onTop (s : WG) (source : Nat) (controller : Option Nat) (o : GO)
    (allowed : stackRestricted s.g source 1 = false)
    (absent : s.g.objs.find? (fun candidate => candidate.p.id == source && candidate.zone == .stack) = none)
    (saved : s.g.stackLki.find? (fun candidate => candidate.p.id == source && candidate.zone == .stack) = some o) :
    (copyWG s source controller true).stack = (s.g.fresh, 0) :: s.stack := by
  simp [copyWG, allowed, copySource_saved s.g source o absent saved]

theorem cannotCounter (s : WG) (id : Nat) (h : stackRestricted s.g id 0 = true) :
    counterWG s id = s := by simp [counterWG, h]

theorem cannotCopy (s : WG) (id : Nat) (controller : Option Nat) (h : stackRestricted s.g id 1 = true) :
    copyWG s id controller = s := by simp [copyWG, h]

theorem copy_T2 (s : WG) (t : Nat) (c : Option Nat) (h : T2 s)
    (lastKnown : Bool := false) : T2 (copyWG s t c lastKnown) := by
  unfold copyWG
  split
  · exact h
  split
  · exact h
  · rename_i o hf
    have zone := copySource_stack s.g t lastKnown o hf
    have hflt : s.g.objs.filter (fun x => x.p.id != s.g.fresh) = s.g.objs := by
      rw [List.filter_eq_self]; intro o ho; have := h.1.1 o ho; simp; omega
    have v := freshMove s.g.objs s.g.fresh s.g.fresh
      (spellCopyObject s c o) rfl h.1.1 h.1.2
    rw [hflt] at v
    refine ⟨v, ⟨?_, ?_, h.2.2.2⟩⟩
    · intro x hx hs
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, zone⟩
      · obtain ⟨o', ho', hid, hz⟩ := h.2.1 x hx hs
        exact ⟨o', List.mem_append_left _ ho', hid, hz⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.2.2.1 x hx
      · exact ⟨fun _ => rfl, by show o.zone ≠ _; rw [zone]; decide⟩

end CR.GameValidStack

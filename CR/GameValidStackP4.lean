import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
import CR.GameValidStackP1
import CR.GameValidStackP2
import CR.GameValidStackP3
import CR.Phasing
import CR.StickerClock
import CR.ActEv
-- part 4 of CR.GameValidStack (lines 992-1324 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid

def stormFlag : Nat := 207
def gravestormFlag : Nat := 216
def replicateFlag : Nat := 250
def conspireFlag : Nat := 254
def demonstrateFlag : Nat := 255
def demonstrateChoiceTag : Nat := 151

def copyTriggerEntry (g : Game) (entry : Nat × Nat) : Bool :=
  isKT entry && !isGT entry && (g.kwT[ktJ entry]?).any (fun row => row.flag == stormFlag || row.flag == gravestormFlag || row.flag == replicateFlag || row.flag == conspireFlag)

/-- Reuse spell copying for each copy, preserving its choices and
allocating a separate stack identity each time. -/
def copyBatch (source : Nat) (controller : Option Nat) : Nat → WG → WG
  | 0, s => s
  | count + 1, s => copyBatch source controller count (copyWG s source controller true)

theorem copyBatch_preserves (source : Nat) (controller : Option Nat) (count : Nat)
    (P : WG → Prop) (single : ∀ s, P s → P (copyWG s source controller true))
    (s : WG) (initial : P s) : P (copyBatch source controller count s) := by
  induction count generalizing s with
  | zero => exact initial
  | succ count ih => exact ih _ (single _ initial)

/-- Ownership or control of a live object witnesses the player's seat
for the copy path. -/
def copyControllerWitness (g : Game) (player : Nat) : Option Nat :=
  (g.objs.find? (fun o => o.p.ctrl == player || o.owner == player)).map (fun _ => player)

def copyTriggerController (g : Game) (entry : Nat × Nat) : Option Nat :=
  copyControllerWitness g (ktC entry)

theorem copyControllerWitness_member (g : Game) (player controller : Nat)
    (found : copyControllerWitness g player = some controller) :
    ∃ o ∈ g.objs, o.p.ctrl = controller ∨ o.owner = controller := by
  unfold copyControllerWitness at found
  obtain ⟨o, located, same⟩ := Option.map_eq_some_iff.mp found
  subst controller
  have seat := List.find?_some located
  simp only [Bool.or_eq_true, beq_iff_eq] at seat
  exact ⟨o, List.mem_of_find?_eq_some located, seat⟩

def demonstrateEntry (g : Game) (entry : Nat × Nat) : Bool :=
  isKT entry && !isGT entry && (g.kwT[ktJ entry]?).any (·.flag == demonstrateFlag)

def demonstrateOpponent (g : Game) (entry : Nat × Nat) : Option Nat :=
  ((g.ext demonstrateChoiceTag).findSome? fun
    | [source, ability, player, opponent] =>
      if source == Int.ofNat entry.1 && ability == Int.ofNat entry.2 &&
          player == Int.ofNat (ktC entry) && 0 ≤ opponent && liveP g opponent.toNat &&
          teamOf g opponent.toNat != teamOf g player.toNat then some opponent.toNat else none
    | _ => none).bind (copyControllerWitness g)

theorem demonstrateOpponent_member (g : Game) (entry : Nat × Nat) (opponent : Nat)
    (found : demonstrateOpponent g entry = some opponent) :
    ∃ o ∈ g.objs, o.p.ctrl = opponent ∨ o.owner = opponent := by
  unfold demonstrateOpponent at found
  obtain ⟨player, _, witness⟩ := Option.bind_eq_some_iff.mp found
  exact copyControllerWitness_member g player opponent witness

def resolveTriggeredCopies (entry : Nat × Nat) (s : WG) : WG :=
  if demonstrateEntry s.g entry then
    match copyTriggerController s.g entry, demonstrateOpponent s.g entry with
    | some controller, some opponent =>
      copyWG (copyWG s entry.1 (some controller)) entry.1 (some opponent)
    | _, _ => s
  else if copyTriggerEntry s.g entry then
    match copyTriggerController s.g entry with
    | some controller => copyBatch entry.1 (some controller) (ktX entry) s
    | none => s
  else s

theorem demonstrate_copies_in_order (s : WG) (entry : Nat × Nat) (controller opponent : Nat)
    (trigger : demonstrateEntry s.g entry = true)
    (caster : copyTriggerController s.g entry = some controller)
    (chosen : demonstrateOpponent s.g entry = some opponent) :
    resolveTriggeredCopies entry s =
      copyWG (copyWG s entry.1 (some controller)) entry.1 (some opponent) := by
  simp [resolveTriggeredCopies, trigger, caster, chosen]

theorem resolveTriggeredCopies_preserves (entry : Nat × Nat) (s : WG) (P : WG → Prop)
    (single : ∀ t c lastKnown, (∃ o ∈ s.g.objs, o.p.ctrl = c ∨ o.owner = c) → P t →
      P (copyWG t entry.1 (some c) lastKnown))
    (initial : P s) : P (resolveTriggeredCopies entry s) := by
  unfold resolveTriggeredCopies
  split
  · split
    · rename_i controller opponent casterFound opponentFound
      exact single _ _ false (demonstrateOpponent_member _ _ _ opponentFound)
        (single _ _ false (copyControllerWitness_member _ _ _ casterFound) initial)
    · exact initial
  · split
    · split
      · rename_i controller found
        exact copyBatch_preserves _ _ _ P
          (fun t ht => single t controller true (copyControllerWitness_member _ _ _ found) ht) s initial
      · exact initial
    · exact initial

#guard
  let source : SB.Perm :=
    { id := 1, name := 10, ctrl := 0, tough := 0, damage := 0, dt := false,
      legend := false, ctype := 2 ^ SB.CT.instant }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let replicate : KT := { flag := replicateFlag, zone := .stack, pat := fun _ _ _ _ => none }
  let stolen : GO :=
    { zone := .battlefield, owner := 1
      p := { source with id := 0, name := 11, ctype := 2 ^ SB.CT.creature,
                         creatureOrBattle := true, tough := 2 } }
  let game : Game := {
    objs := [{ zone := .stack, p := { source with ctrl := 1 } }, stolen]
    pls := [player, player]
    fresh := 2
    kwT := [replicate]
    ext := fun tag =>
      if tag == 55 then [[1, 3, 5]]
      else if tag == 52 then [[1, 0, 0, 1]]
      else [] }
  let onStack : WG := { g := game, stack := [(1, 0)] }
  let gone := counterWG onStack 1
  let ordinary := copyWG gone 1 (some 0)
  let key := (1, kwKey 0 0 1 2)
  let copies := resolveTriggeredCopies key gone
  let restricted := { onStack with g.ext := fun tag =>
    if tag == stackRestrictionTag then [[10, 1]] else game.ext tag }
  let notCopied := resolveTriggeredCopies key (counterWG restricted 1)
  gone.stack.isEmpty && ordinary.stack.isEmpty && notCopied.stack.isEmpty &&
    copies.stack == [(4, 0), (3, 0)] &&
    (objById copies.g 3).any (fun o => o.zone == .stack && o.copy && o.p.name == 10 && o.owner == 1 && o.p.ctrl == 1) &&
    (objById copies.g 4).any (fun o => o.zone == .stack && o.copy && o.p.name == 10 && o.owner == 1 && o.p.ctrl == 1) &&
    (copies.spellCopies.lookup 3).any
      (fun origin => origin.original == 1 && origin.targetChanges == [[3, 0, 0, 1]]) &&
    (copies.spellCopies.lookup 4).any
      (fun origin => origin.original == 1 && origin.targetChanges == [[4, 0, 0, 1]]) &&
    (copies.g.ext 55).contains [3, 3, 5] &&
    (copies.g.ext 55).contains [4, 3, 5] &&
    copies.g.evs == gone.g.evs

/-- resolving entry: effect-language part, then optionally counter a spell, then optionally copy one -/
def effCC (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) : (Nat × Nat) → WG → WG := fun x s =>
  let s' := effC (fun y => ((tbl y).1, (tbl y).2.1)) x s
  match (tbl x).2.2 with
  | none => resolveTriggeredCopies x s'
  | some t => copyWG s' t (ctlOf s'.g x.1)

theorem effCC_T2 (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) : ∀ x s, T2 s → T2 (effCC tbl x s) := by
  intro x s h
  have h1 := effC_T2 (fun y => ((tbl y).1, (tbl y).2.1)) x s h
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ T2 (fun t c lastKnown _ ht => copy_T2 t _ (some c) ht lastKnown) h1
  · exact copy_T2 _ _ _ h1

def TMove.applyCC (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) : TMove → CS → CS
  | .base .pass, c => { c with ps := gpassPrepared R.table R.abil (effCC (fun x => (R.eff x, ctr x, cpy x))) c.ps }
  | m, c => m.apply R c

def tplayCC (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (ms : List TMove) (c : CS) : CS :=
  ms.foldl (fun c m => m.applyCC R ctr cpy c) c

/-- THEOREM: counterspells + spell copies + combat + turn steps + SBAs: no input sequence breaks any invariant -/
theorem tplayCC_inv (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) :
    ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplayCC R ctr cpy ms c)
  | [], c, h => h
  | m :: ms, c, h => by
    show Inv (tplayCC R ctr cpy ms (m.applyCC R ctr cpy c))
    apply tplayCC_inv R ctr cpy ms
    unfold TMove.applyCC; split
    · exact gpass_T3 _ _ _ (effCC_T2 _) c h
    · exact tmove_inv R _ c h

/-! ## after every priority window the board is settled (117.5 + 704.3): consequences -/

/-- the 704.5m/303.4 condition an Aura satisfies on a settled board -/
def AuraOK (V : SB.G) (o : SB.Perm) : Prop :=
  (∃ t, o.attached = some t ∧ o.attachOK = true ∧ (∃ x ∈ V.bf, x.id = t ∧ SB.hostA o x = true) ∧ t ≠ o.id ∧ o.enchK ≠ 4) ∨
  (o.attached = none ∧ ∃ q, o.attachedPl = some q ∧ o.enchK = 4 ∧ (V.pls[q]?).any (fun p => !p.lost) = true ∧ V.shieldPl q o.id = false)

/-- 704.5m/303.4c-d: on a settled board every Aura enchants, legally, a permanent that exists (not
itself, matching its enchant restriction) or a player still in the game -/
theorem settled_auras (g : Game) (h : Gm.applies g = false) :
    ∀ o ∈ (bfView g).bf, o.aura = true → AuraOK (bfView g) o := by
  intro o ho ha
  have hd : SB.dies (bfView g) o = false := by
    simp only [Gm.applies, SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
    simpa using h.1.1.1.2 o ho
  unfold SB.dies at hd
  simp only [Bool.or_eq_false_iff, ha, Bool.true_and] at hd
  have hm := hd.2
  revert hm; cases hat : o.attached with
  | none =>
    cases hp : o.attachedPl with
    | none => simp
    | some q =>
      intro hm
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hm
      exact Or.inr ⟨hat, q, hp, hm.1.1, hm.1.2, hm.2⟩
  | some t =>
    intro hm
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, ne_eq] at hm
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, h3⟩, h4⟩ := hm   -- R36: + the Role disjunct (704.5z)
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨x, hx, hxi, hxh⟩ := h4
    exact Or.inl ⟨t, hat, h2, ⟨x, hx, hxi, hxh⟩, h1, h3⟩


/-- 704.5f/g: on a settled board no creature has toughness ≤ 0 -/
theorem settled_tough (g : Game) (h : Gm.applies g = false) : ∀ o ∈ (bfView g).bf, o.isCreature = true → 0 < o.tough := by
  intro o ho hc
  have hd : SB.dies (bfView g) o = false := by
    simp only [Gm.applies, SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
    simpa using h.1.1.1.2 o ho
  unfold SB.dies at hd
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, hc] at hd
  rcases hd.1.1.1.1.1.1 with h1 | h1
  · cases h1
  · have h2 := h1.1; simp only [decide_eq_false_iff_not] at h2; omega

/-- the check move always leaves a settled board -/
theorem check_settled (R : Rules) (n active : Nat) (c : CS) :
    Gm.applies ((TMove.check n active).apply R c).ps.s.g = false :=
  (siegePriorityWindow_ready R.abil n active c.ps.s).1

theorem settled_parts (g : Game) (h : Gm.applies g = false) :
    (∀ p ∈ (bfView g).pls, SB.loses p = false) ∧ (∀ o ∈ (bfView g).bf, SB.chg (bfView g) o = false) := by
  simp only [Gm.applies, SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact ⟨fun p hp => by simpa using h.1.1.1.1 p hp, fun o ho => by simpa using h.1.1.2 o ho⟩

/-- 704.5a/b/c: on a settled board every player still in the game has life > 0, did not draw
from an empty library, and has fewer than 10 poison counters -/
theorem settled_players (g : Game) (h : Gm.applies g = false) :
    ∀ p ∈ (bfView g).pls, p.lost = false → 0 < p.life ∧ p.drewEmpty = false ∧ p.poison < 10 := by
  intro p hp hl
  have := (settled_parts g h).1 p hp
  simp only [SB.loses, hl, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  refine ⟨?_, ?_, ?_⟩ <;> simp_all <;> omega

/-- 704.5q/n/p: on a settled board no permanent has both plus and minus counters, and no
Equipment/creature is attached illegally or to something gone -/
theorem settled_counters (g : Game) (h : Gm.applies g = false) :
    ∀ o ∈ (bfView g).bf, SB.both o = false ∧ SB.unatt (bfView g) o = false := by
  intro o ho
  have := (settled_parts g h).2 o ho
  simp only [SB.chg, Bool.or_eq_false_iff] at this
  exact ⟨this.1.1, this.1.2⟩

/-! ## 608.2n: a resolved spell's card leaves the stack (graveyard, or battlefield for permanents) -/

def safeZ (z : Zone) : Zone := if z = .stack ∨ z = .outside then .graveyard else z   -- a spell never resolves outside the game (400.11b)

theorem safeZ_ne (z : Zone) : safeZ z ≠ .stack := by unfold safeZ; split <;> simp_all

theorem safeZ_out (z : Zone) : safeZ z ≠ .outside := by unfold safeZ; split <;> simp_all

/-! ## 712.8/613.7f (R31, GAPS 331): permanents turned over by the resolving effect (Game.tfq) -/

/-- status bits kept in `kw` that are not printed characteristics (702.122a eotCre 18, "can't block"
22): they stay when the face changes (OWN CALL, HOLES R31-2; 701.27f effects keep applying) -/
def faceKeep : Nat := 2 ^ 18 ||| 2 ^ 22

/-- 712.8: the up face supplies the base characteristics. Keyword counters stay on the permanent
and contribute through layer 6. -/
def faceSet (f : FaceC) (p : SB.Perm) : SB.Perm :=
  { p with kw := f.kw ||| (p.kw &&& faceKeep), kwp := f.kwp, color := f.color, tyP := f.tyP }

theorem faceSet_keeps_keyword_counters (f : FaceC) (p : SB.Perm) :
    (faceSet f p).ctrs = p.ctrs ∧ (faceSet f p).kwc = p.kwc := ⟨rfl, rfl⟩

/-- Install a turned permanent's printed face. A copy effect still
supplies its visible characteristics until the copy effect ends. -/
def wearPrintedFace (stamp : Nat) (face : SB.Perm) (o : GO) : GO :=
  match o.cvo with
  | none => { o with p := { wear face o.p with ts := stamp } }
  | some own =>
    { o with cvo := some (wear face own), p := { o.p with ts := stamp } }

theorem wearPrintedFace_kept (stamp : Nat) (face : SB.Perm) :
    Kept (wearPrintedFace stamp face) := by
  intro o
  unfold wearPrintedFace
  split <;> simp [wear]

/-- 613.7f: a permanent turned over gets a new timestamp (g.fresh, as 613.7e attaching); with face
data, its face's characteristics (712.8) -/
def tfO (g : Game) (o : GO) : GO :=
  if onBf o then
    match g.tfq.find? (·.1 == o.p.id) with
    | some e => match e.2 with
      | some f => { o with p := faceSet f { o.p with ts := g.fresh } }
      | none => { o with p := { o.p with ts := g.fresh } }
    | none => o
  else o

private def tfTargets (g : Game) : List GO :=
  g.objs.filter (fun o => onBf o && (g.tfq.find? (·.1 == o.p.id)).isSome)

/-- A nonempty batch renews the host timestamps, then assigns later stamps
to their stickers in order. -/
def tfApply (g : Game) : Game :=
  let targets := tfTargets g
  let base := { g with fresh := g.fresh + (if targets.isEmpty then 0 else 1) }
  let stamped := StickerClock.renewMany base (targets.map (·.p.id))
  { g with objs := g.objs.map (tfO g), tfq := [], fresh := stamped.fresh, ext := stamped.ext }

theorem tfApply_ext_other (g : Game) (tag : Nat) (other : tag ≠ StickerTrace.tag) :
    (tfApply g).ext tag = g.ext tag := by
  simp [tfApply, StickerClock.renewMany_ext_other, other]

theorem tfApply_fresh_le (g : Game) : g.fresh ≤ (tfApply g).fresh := by
  exact Nat.le_trans (Nat.le_add_right _ _)
    (StickerClock.renewMany_fresh_le
      { g with fresh := g.fresh + (if (tfTargets g).isEmpty then 0 else 1) }
      ((tfTargets g).map (·.p.id)))

theorem tfApply_fresh_of_request (g : Game) (o : GO) (e : Nat × Option FaceC)
    (mem : o ∈ g.objs) (battlefield : onBf o = true)
    (pending : g.tfq.find? (·.1 == o.p.id) = some e) :
    g.fresh + 1 ≤ (tfApply g).fresh := by
  have target : o ∈ tfTargets g := by simp [tfTargets, mem, battlefield, pending]
  have nonempty : (tfTargets g).isEmpty = false := by
    cases eq : tfTargets g with
    | nil => simp [eq] at target
    | cons => rfl
  simpa only [tfApply, nonempty, Bool.false_eq_true, ite_false] using
    StickerClock.renewMany_fresh_le { g with fresh := g.fresh + 1 } ((tfTargets g).map (·.p.id))

theorem tfO_pure (g : Game) : Pure (tfO g) := by
  intro o; unfold tfO; split
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem tfO_keep (g : Game) (o : GO) : (tfO g o).owner = o.owner ∧ (tfO g o).p.ctrl = o.p.ctrl := by
  unfold tfO; split
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- an object-preserving edit (Pure) keeps the two stack/game invariants -/
theorem mapT2 (f : GO → GO) (hf : Pure f) (s : WG) (h : T2 s) : T2 { s with g := { s.g with objs := s.g.objs.map f } } := by
  have hi : ({ s.g with objs := s.g.objs.map f } : Game).objs.map (fun o => (o.p.id, o.zone)) =
      s.g.objs.map (fun o => (o.p.id, o.zone)) := by
    simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, (hf o).1, (hf o).2.1]
  have hz : ({ s.g with objs := s.g.objs.map f } : Game).objs.map zt = s.g.objs.map zt := by
    simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, zt, (hf o).2.1, (hf o).2.2]
  exact ⟨transfer _ _ hi rfl h.1, tap_inv s _ s.stack hz (keeps_of_map _ _ hi) (fun x hx => Or.inl hx) h.2⟩

theorem tfApply_T2 (s : WG) (h : T2 s) : T2 { s with g := tfApply s.g } := by
  let mapped := { s with g := { s.g with objs := s.g.objs.map (tfO s.g) } }
  have old : T2 mapped := mapT2 (tfO s.g) (tfO_pure s.g) s h
  exact ⟨transfer_fresh_le mapped.g (tfApply s.g) rfl (tfApply_fresh_le s.g) old.1, old.2⟩

/-! ## 701.65a (R31, GAPS 324): stack objects the resolving effect exiles (Game.sxo) -/

/-- exile spell object t from the stack (leaveStack); a card (not a token or copy, 701.65a "for each
card") gets the lasting permission for its owner on its new exile id (400.7) when a cost is given -/
def sxoOne (s : WG) (e : Nat × Option Cost) : WG :=
  match e.2, s.g.objs.find? (fun o => o.p.id == e.1 && o.zone == .stack) with
  | some k, some o =>
    if o.token || o.copy then leaveStack s e.1 .exile
    else { leaveStack s e.1 .exile with g := { (leaveStack s e.1 .exile).g with lcast := (o.owner, s.g.fresh, k) :: (leaveStack s e.1 .exile).g.lcast } }
  | _, _ => leaveStack s e.1 .exile

def sxoGo : List (Nat × Option Cost) → WG → WG
  | [], s => s
  | e :: es, s => sxoGo es (sxoOne s e)

abbrev prepareSpellProfile := ReplGame.prepareProfileForEntry

/-- 723.3c: check the objects recorded as phased out before the event.
Only those that returned and still have prepared can create a copy. -/
def phasePrepare (returning : List (Nat × Bool)) (g : Game) : Game :=
  returning.foldl (fun state entry => PrepareOne.ensureCopy prepareSpellProfile state entry.1) g

theorem phasePrepare_frame {α : Type} (read : Game → α)
    (append : ∀ (g : Game) (o : GO) (fresh : Nat),
      read { g with objs := g.objs ++ [o], fresh } = read g)
    (returning : List (Nat × Bool)) (g : Game) :
    read (phasePrepare returning g) = read g := by
  induction returning generalizing g with
  | nil => rfl
  | cons entry rest ih =>
    change read (phasePrepare rest (PrepareOne.ensureCopy prepareSpellProfile g entry.1)) = read g
    rw [ih]
    rcases PrepareOne.ensureCopy_cases prepareSpellProfile g entry.1 with same | ⟨_, _, _, same⟩
    · rw [same]
    · rw [same, append]

/-! ## W3c (610.4, 702.26): phasing requested by a resolving effect (Game.phq), carried out right after it -/

/-- the permanents of ids now on the battlefield (phase out) / phased out directly (phase in) -/
def phOne (g : Game) (r : List Nat × Bool) : Game :=
  if r.2 then
    let ids := r.1.filter (fun i => g.objs.any (fun o => o.p.id == i && o.zone == .battlefield))
    { phaseOut g ids with evs := g.evs ++ ids.map Event.phasedOut }
  else phaseIn g (r.1.filter (fun i => g.out.contains (i, true)))

theorem phz_T2 (L : List Nat) (z : Zone) (hz : z = .battlefield ∨ z = .phased) (s : WG) (h : T2 s) (g' : Game)
    (hg : g'.objs = s.g.objs.map (phz L z)) (hf : g'.fresh = s.g.fresh) : T2 { s with g := g' } := by
  obtain ⟨⟨h1, h2⟩, h4, h5, hp⟩ := h
  have hid : g'.objs.map (·.p.id) = s.g.objs.map (·.p.id) := by
    rw [hg, List.map_map]; apply List.map_congr_left; intro o _; simp
  refine ⟨⟨fun o' ho' => ?_, ?_⟩, fun x hx hs => ?_, fun o' ho' => ?_, hp⟩
  · rw [hg] at ho'; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'
    show (phz L z o).p.id < g'.fresh; rw [hf]; simpa using h1 o ho
  · show (g'.objs.map (·.p.id)).Nodup; rw [hid]; exact h2
  · obtain ⟨o, ho, hi, hoz⟩ := h4 x hx hs
    refine ⟨phz L z o, by show phz L z o ∈ g'.objs; rw [hg]; exact List.mem_map_of_mem ho, by simpa using hi, ?_⟩
    rw [phz_other L z o (by rw [hoz]; decide) (by rw [hoz]; decide)]; exact hoz
  · rw [hg] at ho'; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'
    by_cases hb : o.zone = .battlefield ∨ o.zone = .phased
    · rcases phz_bf L o z hz hb with e | e
      · exact ⟨fun hs => (by rw [e] at hs; cases hs), by rw [e]; decide⟩
      · exact ⟨fun hs => (by rw [e] at hs; cases hs), by rw [e]; decide⟩
    · have h1 : o.zone ≠ .battlefield := fun h => hb (.inl h)
      have h2 : o.zone ≠ .phased := fun h => hb (.inr h)
      rw [phz_other L z o h1 h2]
      exact ⟨fun hs => by rw [phz_token]; exact (h5 o ho).1 hs, (h5 o ho).2⟩
theorem phOne_T2 (s : WG) (r : List Nat × Bool) (h : T2 s) : T2 { s with g := phOne s.g r } := by
  unfold phOne; split
  · exact phz_T2 _ .phased (.inr rfl) s h _ rfl rfl
  · exact phz_T2 _ .battlefield (.inl rfl) s h _ rfl rfl

/-- one request on the objects / phased-out list / log carried along (every other field is g's) -/
def phStepF (g : Game) (acc : List GO × List (Nat × Bool) × List Event) (r : List Nat × Bool) :
    List GO × List (Nat × Bool) × List Event :=
  let g'' := phOne { g with objs := acc.1, out := acc.2.1, evs := acc.2.2 } r
  (g''.objs, g''.out, g''.evs)

def phFold (g : Game) : List GO × List (Nat × Bool) × List Event := g.phq.foldl (phStepF g) (g.objs, g.out, g.evs)

/-- the requests are taken (cleared) and carried out in order; written as an update of the objects,
the phased-out list and the log only, so every other field is g's by definition -/
def phApply (g : Game) : Game := { g with objs := (phFold g).1, out := (phFold g).2.1, evs := (phFold g).2.2, phq := [] }

theorem T2_objs (s : WG) (g1 g2 : Game) (h : T2 { s with g := g1 }) (ho : g2.objs = g1.objs) (hf : g2.fresh = g1.fresh) :
    T2 { s with g := g2 } := by
  obtain ⟨⟨h1, h2⟩, h4, h5, hp⟩ := h
  refine ⟨⟨fun o hm => ?_, ?_⟩, fun x hx hs => ?_, fun o hm => ?_, hp⟩
  · rw [ho] at hm; rw [hf]; exact h1 o hm
  · show (g2.objs.map (·.p.id)).Nodup; rw [ho]; exact h2
  · obtain ⟨o, hm, hh⟩ := h4 x hx hs; exact ⟨o, by show o ∈ g2.objs; rw [ho]; exact hm, hh⟩
  · rw [ho] at hm; exact h5 o hm

theorem phApply_T2 (s : WG) (h : T2 s) : T2 { s with g := phApply s.g } := by
  have key : ∀ (l : List (List Nat × Bool)) (acc : List GO × List (Nat × Bool) × List Event),
      T2 { s with g := { s.g with objs := acc.1, out := acc.2.1, evs := acc.2.2 } } →
      T2 { s with g := { s.g with objs := (l.foldl (phStepF s.g) acc).1, out := (l.foldl (phStepF s.g) acc).2.1,
                                  evs := (l.foldl (phStepF s.g) acc).2.2 } } := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons r rs ih =>
      intro acc ha; refine ih _ ?_
      have h1 := phOne_T2 { s with g := { s.g with objs := acc.1, out := acc.2.1, evs := acc.2.2 } } r ha
      exact T2_objs s _ _ h1 rfl (by unfold phOne; split <;> rfl)
  have := key s.g.phq (s.g.objs, s.g.out, s.g.evs) h
  exact T2_objs s _ _ this rfl rfl

/-- A prepared copy remains linked to a source currently on the battlefield. -/
def keepPrepareCopy (g : Game) (o : GO) : Bool :=
  o.prepareSource.isNone || (PrepareOne.controllerOf g o).isSome

private theorem keepPrepareCopy_stack (g : Game) (o : GO) (stack : o.zone = .stack) :
    keepPrepareCopy g o = true := by
  simp [keepPrepareCopy, GO.prepareSource, stack]

def expirePrepareCopies (g : Game) : Game :=
  { g with objs := g.objs.filter (keepPrepareCopy g) }

/-- Resolve one phasing request and process the prepared copies affected by it
before the next request. -/
def preparedPhasingStep (g : Game) (request : List Nat × Bool) : Game :=
  let moved := phOne g request
  let state := { g with objs := moved.objs, out := moved.out, evs := moved.evs, lki := moved.lki }
  if request.2 then expirePrepareCopies state else phasePrepare g.out state

def preparedPhasing (g : Game) : Game :=
  let finished := g.phq.foldl preparedPhasingStep g
  { g with
    objs := finished.objs
    out := finished.out
    evs := finished.evs
    lki := finished.lki
    fresh := finished.fresh
    phq := [] }

theorem phasePrepare_T2 (returning : List (Nat × Bool)) (s : WG) (h : T2 s) :
    T2 { s with g := phasePrepare returning s.g } := by
  induction returning generalizing s with
  | nil => exact h
  | cons entry rest ih =>
    let effect := EffI.prepareCopy entry.1 prepareSpellProfile
    let added := { s with g := effect.run s.g }
    have valid : T2 added := by
      refine ⟨effect.valid _ h.1, ⟨?_, CR.GameValidStack.EffI.valid5 effect _ h.2.2.1, h.2.2.2⟩⟩
      intro key present spell
      obtain ⟨o, member, id, zone⟩ := h.2.1 key present spell
      exact ⟨o, PrepareOne.ensureCopy_mem _ _ _ _ member, id, zone⟩
    exact ih added valid

theorem expirePrepareCopies_T2 (s : WG) (h : T2 s) :
    T2 { s with g := expirePrepareCopies s.g } := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, h.2.2.2⟩⟩
  · exact fun o member => h.1.1 o (List.mem_filter.mp member).1
  · exact (List.filter_sublist.map (fun o : GO => o.p.id)).nodup h.1.2
  · intro key present spell
    obtain ⟨o, member, id, zone⟩ := h.2.1 key present spell
    exact ⟨o, List.mem_filter.mpr ⟨member, keepPrepareCopy_stack _ _ zone⟩, id, zone⟩
  · exact fun o member => h.2.2.1 o (List.mem_filter.mp member).1

theorem preparedPhasingStep_T2 (s : WG) (request : List Nat × Bool) (h : T2 s) :
    T2 { s with g := preparedPhasingStep s.g request } := by
  let moved := phOne s.g request
  let state := { s.g with objs := moved.objs, out := moved.out, evs := moved.evs, lki := moved.lki }
  have afterMove : T2 { s with g := state } :=
    T2_objs s moved state (phOne_T2 s request h) rfl (by unfold state moved phOne; split <;> rfl)
  change T2 { s with g := if request.2 then expirePrepareCopies state else phasePrepare s.g.out state }
  split
  · exact expirePrepareCopies_T2 { s with g := state } afterMove
  · exact phasePrepare_T2 s.g.out { s with g := state } afterMove

theorem preparedPhasing_T2 (s : WG) (h : T2 s) : T2 { s with g := preparedPhasing s.g } := by
  have fold (requests : List (List Nat × Bool)) (g : Game) (current : T2 { s with g }) :
      T2 { s with g := requests.foldl preparedPhasingStep g } := by
    induction requests generalizing g with
    | nil => exact current
    | cons rq rest ih =>
      exact ih _ (preparedPhasingStep_T2 { s with g } rq current)
  exact T2_objs s _ _ (fold s.g.phq s.g h) rfl rfl

def sxoRun (s : WG) : WG := sxoGo s.g.sxo { s with g := tfApply (preparedPhasing { s.g with sxo := [] }) }   -- W3c: the phasing requests first

/-- frame principle: a transitive relation that holds for clearing the requests and for one exile
holds for the whole run -/
theorem sxoRun_ind (P : WG → WG → Prop) (hr : ∀ s, P s s) (htr : ∀ a b c, P a b → P b c → P a c)
    (h0 : ∀ s : WG, P s { s with g := tfApply (preparedPhasing { s.g with sxo := [] }) }) (h1 : ∀ s e, P s (sxoOne s e)) (s : WG) :
    P s (sxoRun s) := by
  have go : ∀ es t, P t (sxoGo es t) := by
    intro es; induction es with
    | nil => intro t; exact hr t
    | cons e es ih => intro t; exact htr _ _ _ (h1 t e) (ih _)
  exact htr _ _ _ (h0 s) (go _ _)

/-- the same for a one-state property -/
theorem sxoRun_pres (Q : WG → Prop) (h0 : ∀ s : WG, Q s → Q { s with g := tfApply (preparedPhasing { s.g with sxo := [] }) })
    (h1 : ∀ s e, Q s → Q (sxoOne s e)) (s : WG) (h : Q s) : Q (sxoRun s) := by
  have go : ∀ es t, Q t → Q (sxoGo es t) := by
    intro es; induction es with
    | nil => intro t ht; exact ht
    | cons e es ih => intro t ht; exact ih _ (h1 t e ht)
  exact go _ _ (h0 s h)

theorem sxoOne_T2 (s : WG) (e : Nat × Option Cost) (h : T2 s) : T2 (sxoOne s e) := by
  have hl := leave_inv s e.1 .exile (by decide) (by decide) h.1 h.2
  unfold sxoOne; split
  · split
    · exact hl
    · exact hl
  · exact hl

theorem sxoRun_T2 (s : WG) (h : T2 s) : T2 (sxoRun s) :=
  sxoRun_pres T2 (fun s h => tfApply_T2 _ (preparedPhasing_T2 { s with g := { s.g with sxo := [] } } h)) sxoOne_T2 s h

/-- The layout of a resolving face-up spell using an inset profile. -/
def resolvingInset (g : Game) (spell : Nat) : Option Nat := do
  if spellUsesFaceDownProfile g spell then none else
    let card ← objById g spell
    if card.zone == .stack && card.altUp then some card.lay else none

/-- 716.3d: a spell resolving with its Adventure characteristics. -/
def resolvingAdventure (g : Game) (spell : Nat) : Bool :=
  resolvingInset g spell == some Lay.adventure

/-- 721.3d: a spell resolving with its Omen characteristics. -/
def resolvingOmen (g : Game) (spell : Nat) : Bool :=
  resolvingInset g spell == some Lay.omen

private theorem adventure_not_omen (g : Game) (spell : Nat)
    (adventure : resolvingAdventure g spell = true) : resolvingOmen g spell = false := by
  have layout : resolvingInset g spell = some Lay.adventure := beq_iff_eq.mp adventure
  simp [resolvingOmen, layout, Lay.adventure, Lay.omen]

@[simp] def reboundConfigTag : Nat := 224
@[simp] def reboundReceiptTag : Nat := 225

/-- 702.88a: check the actual source zone of the spell instance and
the live rebound ability it has on the stack. -/
def reboundApplies (g : Game) (spell : Nat) (destination : Zone) : Bool :=
  destination == .graveyard && !(g.ext reboundConfigTag).isEmpty &&
    !resolvingAdventure g spell && !resolvingOmen g spell && !spellUsesFaceDownProfile g spell &&
    (objById g spell).any (fun o => o.zone == .stack && o.owner == o.p.ctrl && !o.copy && !o.token &&
      (kwP6 g o).any (fun ability => (g.ext reboundConfigTag).any fun
        | [flag, _] => flag == Int.ofNat ability.1
        | _ => false)) &&
    g.evs.any (fun
      | .zone _ id .hand .stack => id == spell
      | _ => false)

/-- A face-down spell resolves as a permanent. An Adventure goes into
exile and an Omen goes into its owner's library. The moves still go
through replacement effects. -/
def spellResolutionZone (g : Game) (spell : Nat) (destination : Zone) : Zone :=
  if spellUsesFaceDownProfile g spell then .battlefield
  else if destination == .graveyard && resolvingAdventure g spell then .exile
  else if destination == .graveyard && resolvingOmen g spell then .library
  else if reboundApplies g spell destination then .exile
  else safeZ destination

theorem spellResolutionZone_rebound (g : Game) (spell : Nat) (destination : Zone)
    (eligible : reboundApplies g spell destination = true) :
    spellResolutionZone g spell destination = .exile := by
  have faces := eligible
  simp only [reboundApplies, Bool.and_eq_true, Bool.not_eq_true'] at faces
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, adventure⟩, omen⟩, up⟩, _⟩, _⟩ := faces
  simp [spellResolutionZone, adventure, omen, up, eligible]

theorem spellResolutionZone_ne_stack (g : Game) (spell : Nat) (destination : Zone) :
    spellResolutionZone g spell destination ≠ .stack := by
  unfold spellResolutionZone
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · exact safeZ_ne _

theorem spellResolutionZone_ne_outside (g : Game) (spell : Nat) (destination : Zone) :
    spellResolutionZone g spell destination ≠ .outside := by
  unfold spellResolutionZone
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · exact safeZ_out _

theorem spellResolutionZone_battlefield (g : Game) (spell : Nat) :
    spellResolutionZone g spell .battlefield = .battlefield := by
  simp [spellResolutionZone, reboundApplies, safeZ]

/-- Grant play permission only when this resolution's own stack exit
actually exiles the original card. A copy receives no permission. -/
def adventureExitRows (before leaving after : Game) (spell : Nat) (destination : Zone) : List (List Int) :=
  if destination == .graveyard && resolvingAdventure before spell &&
      (after.evs.drop leaving.evs.length).contains (.zone spell leaving.fresh .stack .exile) then
    match objById leaving spell with
    | some source =>
      if source.copy || source.token then after.ext adventurePlayTag
      else [(source.p.ctrl : Int), (leaving.fresh : Int)] :: after.ext adventurePlayTag
    | none => after.ext adventurePlayTag
  else after.ext adventurePlayTag

/-- The Omen's owner shuffles after the stack exit, including when a
replacement redirects the card. The copy's shuffle still happens before SBAs. -/
def omenResolutionShuffle (before leaving : Game) (spell : Nat) (destination : Zone) : EffI :=
  if destination == .graveyard && resolvingOmen before spell then
    match objById leaving spell with
    | some o => .seq (.bottom o.owner (fun _ => true)) (ActEv.actEv 13 o.owner 1)
    | none => .prims 0 []
  else .prims 0 []

/-- The owner's library shuffle is logged after the resolving spell's
instructions and stack exit, even when the Omen was a spell copy. -/
theorem omenResolutionShuffle_event (before leaving g : Game) (spell : Nat) (source : GO)
    (omen : resolvingOmen before spell = true) (found : objById leaving spell = some source) :
    ((omenResolutionShuffle before leaving spell .graveyard).run g).evs =
      g.evs ++ [.ext ActEv.evTag [13, (source.owner : Int), 1]] := by
  simp [omenResolutionShuffle, omen, found, EffI.run, ActEv.actEv_run, commitReorder]

@[simp] theorem omenResolutionShuffle_ext (before leaving g : Game) (spell : Nat) (destination : Zone) :
    ((omenResolutionShuffle before leaving spell destination).run g).ext = g.ext := by
  unfold omenResolutionShuffle
  split
  · split
    · simp [EffI.run, ActEv.actEv_run, commitReorder]
    · rfl
  · rfl

/-- Record the exiled identity and the event boundary at the end of
the successful resolution. A redirected or prevented move has no receipt. -/
def reboundExitRows (before leaving after : Game) (spell : Nat) (destination : Zone) : List (List Int) :=
  if reboundApplies before spell destination then
    let arrival := (after.evs.drop leaving.evs.length).findSome? fun
      | .zone old entered .stack .exile => if old == spell then some entered else none
      | _ => none
    match objById leaving spell, arrival with
    | some source, some entered =>
      [Int.ofNat source.p.ctrl, Int.ofNat entered, Int.ofNat after.evs.length] ::
        after.ext reboundReceiptTag
    | _, _ => after.ext reboundReceiptTag
  else after.ext reboundReceiptTag

theorem reboundExitRows_arrived (before leaving after : Game) (spell entered : Nat)
    (destination : Zone) (source : GO)
    (eligible : reboundApplies before spell destination = true)
    (found : objById leaving spell = some source)
    (arrival : ((after.evs.drop leaving.evs.length).findSome? fun
      | .zone old fresh .stack .exile => if old == spell then some fresh else none
      | _ => none) = some entered) :
    reboundExitRows before leaving after spell destination =
      [Int.ofNat source.p.ctrl, Int.ofNat entered, Int.ofNat after.evs.length] ::
        after.ext reboundReceiptTag := by
  simp only [reboundExitRows, eligible, ite_true, found, arrival]

def resolveSpellMove (before : Game) (s : WG) (spell : Nat) (destination : Zone) : WG :=
  let moved := leaveStack s spell (spellResolutionZone before spell destination)
  let ext := fun tag =>
    if tag = adventurePlayTag then adventureExitRows before s.g moved.g spell destination
    else if tag = reboundReceiptTag then reboundExitRows before s.g moved.g spell destination
    else moved.g.ext tag
  { moved with g := { moved.g with ext } }

abbrev entersPreparedTag := ReplGame.intrinsicPreparedTag
abbrev prepareEntryEligible := ReplGame.intrinsicPrepareEligible
abbrev prepareNewPermanent := ReplGame.prepareArrivedPermanent

def intrinsicPrepareEntry (before leaving : Game) (spell : Nat) : EffI :=
  .look (fun g =>
    if (g.evs.drop leaving.evs.length).contains (.zone spell leaving.fresh .stack .battlefield) &&
      (findBf g leaving.fresh).any (fun o => (before.ext entersPreparedTag).contains [(o.p.name : Int)]) &&
      prepareEntryEligible g leaving.fresh then 1 else 0) fun eligible =>
        if eligible = 1 then prepareNewPermanent leaving.fresh else .prims 0 []

theorem intrinsicPrepareEntry_run (before leaving entered : Game) (spell : Nat)
    (moved : (entered.evs.drop leaving.evs.length).contains
      (.zone spell leaving.fresh .stack .battlefield) = true)
    (registered : (findBf entered leaving.fresh).any
      (fun o => (before.ext entersPreparedTag).contains [(o.p.name : Int)]) = true)
    (eligible : prepareEntryEligible entered leaving.fresh = true) :
    (intrinsicPrepareEntry before leaving spell).run entered = (prepareNewPermanent leaving.fresh).run entered := by
  simp only [intrinsicPrepareEntry, EffI.run, moved, registered, eligible, Bool.true_and, ite_true]

def spellExitEffect (before leaving : Game) (spell : Nat) (destination : Zone) : EffI :=
  if destination = .battlefield then intrinsicPrepareEntry before leaving spell
  else omenResolutionShuffle before leaving spell destination

def resolveSpellExit (before : Game) (s : WG) (spell : Nat) (destination : Zone) : WG :=
  let moved := resolveSpellMove before s spell destination
  effOf (fun _ => spellExitEffect before s.g spell destination) (spell, 0) moved

/-- The completion effect changes only objects, identity allocation and events. -/
theorem resolveSpellExit_frame (before : Game) (s : WG) (spell : Nat) (destination : Zone) :
    let moved := resolveSpellMove before s spell destination
    ∃ objects fresh events, resolveSpellExit before s spell destination =
      { moved with g := { moved.g with objs := objects, fresh, evs := events } } := by
  let moved := resolveSpellMove before s spell destination
  let effect := spellExitEffect before s.g spell destination
  let after := effect.run moved.g
  refine ⟨after.objs, after.fresh, after.evs, ?_⟩
  change { moved with g := after } =
    { moved with g := { moved.g with objs := after.objs, fresh := after.fresh, evs := after.evs } }
  dsimp only [after, effect]
  unfold spellExitEffect
  split
  · simp only [intrinsicPrepareEntry, EffI.run]
    split
    · simp only [if_true, prepareNewPermanent, EffI.run]
      let marked := (EffI.desig s.g.fresh PrepareOne.designation true).run moved.g
      let finished := PrepareOne.ensureCopy prepareSpellProfile marked s.g.fresh
      change { moved with g := finished } =
        { moved with g := { moved.g with objs := finished.objs, fresh := finished.fresh, evs := finished.evs } }
      dsimp only [finished]
      rcases PrepareOne.ensureCopy_cases prepareSpellProfile marked s.g.fresh with same | ⟨_, _, _, same⟩ <;>
        rw [same] <;> rfl
    · rfl
  · unfold omenResolutionShuffle
    split
    · split
      · simp [EffI.run, ActEv.actEv_run, commitReorder]
      · rfl
    · rfl

/-- The permission belongs to the resolving spell's controller and
identifies the card's new exile object. -/
theorem resolveSpellExit_permission (before : Game) (s : WG) (spell : Nat) (source : GO)
    (adventure : resolvingAdventure before spell = true)
    (found : objById s.g spell = some source)
    (card : source.copy = false ∧ source.token = false)
    (moved : let after := leaveStack s spell (spellResolutionZone before spell .graveyard)
      (after.g.evs.drop s.g.evs.length).contains (.zone spell s.g.fresh .stack .exile) = true) :
    adventureFor (resolveSpellExit before s spell .graveyard).g source.p.ctrl s.g.fresh = true := by
  dsimp only at moved
  simp only [List.contains_iff_mem] at moved
  simp [resolveSpellExit, effOf, resolveSpellMove, spellExitEffect, adventureFor, adventureExitRows, adventure, found, card.1, card.2, moved]

theorem resolveSpellExit_other (before : Game) (s : WG) (spell : Nat) (destination : Zone)
    (ordinary : destination ≠ .graveyard ∨
      resolvingAdventure before spell = false ∧ resolvingOmen before spell = false ∧
        reboundApplies before spell destination = false)
    (unprepared : destination ≠ .battlefield ∨ before.ext entersPreparedTag = []) :
    resolveSpellExit before s spell destination =
      leaveStack s spell (spellResolutionZone before spell destination) := by
  let moved := leaveStack s spell (spellResolutionZone before spell destination)
  have noRebound : reboundApplies before spell destination = false := by
    rcases ordinary with different | ordinary
    · simp [reboundApplies, different]
    · exact ordinary.2.2
  have extSame : (fun tag => if tag = adventurePlayTag then
      adventureExitRows before s.g moved.g spell destination
      else if tag = reboundReceiptTag then reboundExitRows before s.g moved.g spell destination
      else moved.g.ext tag) = moved.g.ext := by
    funext tag
    by_cases equal : tag = adventurePlayTag
    · subst tag
      rcases ordinary with different | noAdventure
      · simp [adventureExitRows, different]
      · simp [adventureExitRows, noAdventure.1]
    · have unchanged : reboundExitRows before s.g moved.g spell destination = moved.g.ext reboundReceiptTag := by
        simp [reboundExitRows, noRebound]
      rw [if_neg equal, unchanged]
      split
      · rename_i same
        rw [same]
      · rfl
  change { moved with g := ((spellExitEffect before s.g spell destination).run
    { moved.g with ext := _ }) } = moved
  rw [extSame]
  unfold spellExitEffect
  split
  · rename_i battlefield
    rcases unprepared with impossible | unregistered
    · exact False.elim (impossible battlefield)
    · simp [intrinsicPrepareEntry, unregistered, EffI.run, runPrims]
  · rcases ordinary with different | ordinary
    · simp [omenResolutionShuffle, different, EffI.run, runPrims]
    · simp [omenResolutionShuffle, ordinary.2.1, EffI.run, runPrims]

def effF (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone) : (Nat × Nat) → WG → WG :=
  fun x s => let s' := sxoRun (effCC tbl x s)
    if isSpell x then resolveSpellExit s.g s' x.1 (dest x.1) else s'

/-- A successful Adventure resolution keeps its normal stack move
and records the option to play the exiled card. -/
theorem effF_adventure_exile (tbl dest) (x : Nat × Nat) (s : WG)
    (spell : isSpell x = true) (up : spellUsesFaceDownProfile s.g x.1 = false)
    (adventure : resolvingAdventure s.g x.1 = true) (graveyard : dest x.1 = .graveyard) :
    (effF tbl dest x s).g.objs = (leaveStack (sxoRun (effCC tbl x s)) x.1 .exile).g.objs := by
  simp [effF, spell, resolveSpellExit, effOf, resolveSpellMove, spellExitEffect, omenResolutionShuffle, adventure_not_omen _ _ adventure,
    spellResolutionZone, up, adventure, graveyard, EffI.run, runPrims]

#guard
  let front : SB.Perm :=
    { id := 2, name := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false,
      creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let inset := { front with name := 2, creatureOrBattle := false, ctype := 2 ^ SB.CT.instant }
  let adventure : GO := { zone := .stack, p := inset, nrm := some front, alt := [inset], lay := Lay.adventure }
  let onStack (o : GO) : WG := { g := { objs := [o], pls := [], fresh := 3 }, stack := [(2, 0)] }
  let cast := onStack adventure
  let effect := effF (fun _ => (.prims 0 [], none, none)) (fun _ => .graveyard) (2, 0)
  let resolved := effect cast
  let countered := counterWG cast 2
  let copied := effect (onStack { adventure with copy := true })
  let alternate := { resolved.g with objs := resolved.g.objs.map (GO.showAlt 1) }
  let redirected := effect { cast with g := { cast.g with ext := fun tag =>
    if tag == ReplGame.rTag then
      [[-1, 0, 6, 2, ReplGame.zc .stack, ReplGame.zc .exile, 2, ReplGame.zc .hand, 0, -1, 0]]
    else [] } }
  (objById resolved.g 3).any (fun o => o.zone == .exile && o.p.name == 1) &&
    (findCast resolved.g 0 3).isSome && (findCast resolved.g 1 3).isNone &&
    (findCast alternate 0 3).isNone && (findCast copied.g 0 3).isNone &&
    (objById countered.g 3).any (·.zone == .graveyard) && !adventureFor countered.g 0 3 &&
    (objById copied.g 3).any (fun o => o.zone == .exile && ceases o) &&
    (objById redirected.g 3).any (·.zone == .hand) && !adventureFor redirected.g 0 3

#guard
  let dragon : SB.Perm :=
    { id := 2, name := 1, ctrl := 1, tough := 4, damage := 0, dt := false, legend := false,
      creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let inset := { dragon with name := 2, creatureOrBattle := false, ctype := 2 ^ SB.CT.sorcery }
  let omen : GO :=
    { zone := .stack, p := inset, owner := 0, nrm := some dragon, alt := [inset], lay := Lay.omen }
  let library : GO := { zone := .library, p := { dragon with id := 1, name := 3, ctrl := 0 } }
  let onStack (o : GO) : WG :=
    let order := fun id : Nat => if id == 3 then 0 else 1
    { g := { objs := [library, o], pls := [], fresh := 3, rnd := order }, stack := [(2, 0)] }
  let effect := effF (fun _ => (.prims 0 [], none, none)) (fun _ => .graveyard) (2, 0)
  let shuffled := effect (onStack omen)
  let copied := effect (onStack { omen with copy := true })
  let cast := onStack omen
  let countered := counterWG cast 2
  let redirect : Nat → List (List Int) := fun tag => if tag == ReplGame.rTag then
    [[-1, 0, 6, 2, ReplGame.zc .stack, ReplGame.zc .library, 2, ReplGame.zc .graveyard, 0, -1, 0]]
    else []
  let redirected := effect { cast with g := { cast.g with ext := redirect } }
  let shuffleEvent := Event.ext ActEv.evTag [13, 0, 1]
  (shuffled.g.objs.filter (isZ .library 0)).map (·.p.id) == [3, 1] &&
    (objById shuffled.g 3).any (fun o => o.zone == .library && o.p.name == 1) &&
    shuffled.g.evs.contains shuffleEvent && copied.g.evs.contains shuffleEvent &&
    (objById copied.g 3).any ceases &&
    (objById redirected.g 3).any (·.zone == .graveyard) && redirected.g.evs.contains shuffleEvent &&
    (objById countered.g 3).any (·.zone == .graveyard) && !countered.g.evs.contains shuffleEvent

#guard
  let creature : SB.Perm :=
    { id := 2, name := 10, ctrl := 1, tough := 2, damage := 0, dt := false, legend := false,
      creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let inset := { creature with name := 20, creatureOrBattle := false, ctype := 2 ^ SB.CT.instant }
  let preparation : GO := { zone := .stack, p := creature, nrm := some creature, alt := [inset], lay := Lay.prepare }
  let board : WG := { g := { objs := [preparation], pls := [], fresh := 3 }, stack := [(2, 0)] }
  let setup (registered redirected : Bool) : WG := { board with g := { board.g with ext := fun tag =>
    if tag == entersPreparedTag && registered then [[10]]
    else if tag == ReplGame.rTag && redirected then
      [[-1, 0, 6, 2, ReplGame.zc .stack, ReplGame.zc .battlefield, 2, ReplGame.zc .hand, 0, -1, 0]]
    else [] } }
  let resolve := effF (fun _ => (.prims 0 [], none, none)) (fun _ => .battlefield) (2, 0)
  let entered := (resolve (setup true false)).g
  let unregistered := (resolve (setup false false)).g
  let redirected := (resolve (setup true true)).g
  let source := { preparation with zone := .battlefield, p := { creature with id := 1 } }
  let imitator : GO := { zone := .stack, p := { creature with name := 30 } }
  let copyEntry := (resolve { board with g := { board.g with objs := [source, imitator], ext := fun tag =>
    if tag == entersPreparedTag then [[10]] else if tag == 91 then [[2, 0, 0, 2]] else [] } }).g
  let returned := moveBf copyEntry 3 .hand
  let prepared (g : Game) := (findBf g 3).any (fun o => o.p.des.contains PrepareOne.designation)
  prepared entered && (objById entered 4).any (fun o =>
    o.zone == .exile && o.p.name == 20 && PrepareOne.sourceOf o == some 3 &&
      PrepareOne.controllerOf entered o == some 1) &&
    !prepared unregistered && (objById unregistered 4).isNone &&
    (objById redirected 3).any (·.zone == .hand) && (objById redirected 4).isNone &&
    prepared copyEntry && (objById copyEntry 4).any (fun o =>
      o.zone == .exile && o.p.name == 20 && PrepareOne.sourceOf o == some 3) &&
    (objById returned copyEntry.fresh).any (fun o => o.zone == .hand && o.p.name == 30)

theorem effF_T2 (tbl dest) : ∀ x s, T2 s → T2 (effF tbl dest x s) := by
  intro x s h
  have h1 := sxoRun_T2 _ (effCC_T2 tbl x s h)
  unfold effF; split
  · let post := sxoRun (effCC tbl x s)
    let z := spellResolutionZone s.g x.1 (dest x.1)
    let prepared := resolveSpellMove s.g post x.1 (dest x.1)
    have movedOK := leave_inv post x.1 z (spellResolutionZone_ne_stack _ _ _)
      (spellResolutionZone_ne_outside _ _ _) h1.1 h1.2
    have preparedOK : T2 prepared := by
      simpa only [prepared, resolveSpellMove, T2, Valid12, Valid₁, Valid₂, WinOK, Valid₄, Valid₅]
        using movedOK
    exact effOf_T2 (fun _ => spellExitEffect s.g post.g x.1 (dest x.1)) (x.1, 0) prepared preparedOK
  · exact h1

def TMove.applyF (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) : TMove → CS → CS
  | .base .pass, c => { c with ps := gpassPrepared R.table R.abil (effF (fun x => (R.eff x, ctr x, cpy x)) dest) c.ps }
  | m, c => m.apply R c

def tplayF (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) (ms : List TMove) (c : CS) : CS :=
  ms.foldl (fun c m => m.applyF R ctr cpy dest c) c

/-- THEOREM: full loop with spells leaving the stack on resolution, counters, copies, combat,
turn steps and SBAs: no input sequence breaks any invariant -/
theorem tplayF_inv (R : Rules) (ctr cpy dest) :
    ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplayF R ctr cpy dest ms c)
  | [], c, h => h
  | m :: ms, c, h => by
    show Inv (tplayF R ctr cpy dest ms (m.applyF R ctr cpy dest c))
    apply tplayF_inv R ctr cpy dest ms
    unfold TMove.applyF; split
    · exact gpass_T3 _ _ _ (effF_T2 _ _) c h
    · exact tmove_inv R _ c h

/-! ## no orphan spells: every object on the stack has its spell entry (towards Valid₆) -/

def Valid₆ (s : WG) : Prop := ∀ o ∈ s.g.objs, o.zone = .stack → (o.p.id, 0) ∈ s.stack

theorem onObj_ids (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) :
    (onObj g i f).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split
  · simp [hf o]
  · rfl

/-- effects never create stack objects: every stack object after an effect was on the stack before -/
theorem mvBf0_back (g : Game) (t : Nat) : Keeps (mvBf0 g t) g := by
  intro o ho hoz
  unfold mvBf0 moveFirst at ho; split at ho
  · exact ⟨o, ho, rfl, hoz⟩
  · rename_i r hr
    rcases firstTo_mem _ .battlefield g.fresh g.objs r hr o ho with ho | ho
    · exact ⟨o, ho, rfl, hoz⟩
    · exact absurd (ho.symm.trans hoz) (by decide)

theorem mvBf_back (g : Game) (t : Nat) : Keeps (mvBf g t) g :=
  keeps_trans _ _ _ (keeps_of_map _ _ (mvBf_idz g t).symm) (mvBf0_back g t)

theorem attachG_back (g : Game) (a t : Nat) : Keeps (attachG g a t) g := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  · exact keeps_of_map _ _ (onObj_ids g a _ (attachF_id g t)).symm

theorem putOnto_back (g : Game) (t h : Nat) : Keeps (putOnto g t h) g := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  · exact mvBf_back g t
  · exact keeps_trans _ _ _ (attachG_back _ _ _) (mvBf_back g t)

theorem moveBf_back (g : Game) (t : Nat) (z : Zone) (hz0 : ¬(z = .stack ∨ z = .outside)) :
    Keeps (moveBf g t z) g := by
  intro o ho hoz
  unfold moveBf at ho; split at ho
  · exact ⟨o, ho, rfl, hoz⟩
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨ho, _⟩ | rfl
    · exact ⟨o, ho, rfl, hoz⟩
    · exact absurd hoz (fun e => hz0 (.inl e))

/-- R29: back frame of the sacrifice-self cost -/
theorem sacSelf_back (g : Game) (src : Nat) (b : Bool) : Keeps (sacSelf g src b) g := by
  intro x hx hz
  rcases sacSelf_mem g src b x hx with hx | ⟨o, zz, _, hx, _, hzz⟩
  · exact ⟨x, hx, rfl, hz⟩
  · exact moveBf_back g src zz (by rcases hzz with e | e <;> simp [e]) x hx hz

theorem retBf_back (g : Game) (src : Nat) : Keeps (retBf g src) g := by
  intro x hx hz
  rcases retBf_mem g src x hx with hx | ⟨hx, _⟩
  · exact ⟨x, hx, rfl, hz⟩
  · exact moveBf_back g src .hand (by simp) x hx hz

theorem retAll_back : ∀ (l : List Nat) (g : Game), Keeps (retAll g l) g
  | [], g => fun o ho hz => ⟨o, ho, rfl, hz⟩
  | i :: l, g => keeps_trans _ _ _ (retAll_back l (retBf g i)) (retBf_back g i)

theorem EffI.back : ∀ (e : EffI) (g : Game), Keeps (e.run g) g
  | .prims src ps, g => keeps_of_map _ _ (runPrims_keeps_ids src ps g).1.symm
  | .primsK src ps, g => keeps_of_map _ _ (primsK_dk src ps g).ids.symm
  | .leave t z, g => by
      simp only [EffI.run]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · rename_i hz0
        intro o ho hoz
        simp only [StickerClock.renewMoved] at ho
        unfold moveBf at ho; split at ho
        · exact ⟨o, ho, rfl, hoz⟩
        · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
          rcases ho with ⟨ho, _⟩ | rfl
          · exact ⟨o, ho, rfl, hoz⟩
          · exact absurd hoz (fun e => hz0 (.inl e))
  | .prepareCopy source profile, g => by
      intro o member zone
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨original, inset, _, same⟩
      · exact ⟨o, by simpa only [EffI.run, same] using member, rfl, zone⟩
      · simp only [EffI.run, same, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact ⟨o, old, rfl, zone⟩
        · cases zone
  | .offerCopy player source, g => by
      intro o member zone
      rcases offerFreeCopyRun_cases g player source with same | ⟨original, outsideStack, same⟩
      · exact ⟨o, by simpa only [EffI.run, same] using member, rfl, zone⟩
      · simp only [EffI.run, same, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact ⟨o, old, rfl, zone⟩
        · exact False.elim (outsideStack.1 zone)
  | .emblem pl, g => by
      intro o ho hoz
      simp only [EffI.run, emblemG, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact ⟨o, ho, rfl, hoz⟩
      · cases hoz
  | .token p, g => by
      intro o ho hoz
      simp only [EffI.run, create, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact ⟨o, ho, rfl, hoz⟩
      · cases hoz
  | .tokenOf pk, g => by
      intro o ho hoz
      simp only [EffI.run] at ho
      split at ho
      · simp only [create, List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · exact ⟨o, ho, rfl, hoz⟩
        · cases hoz
      · exact ⟨o, ho, rfl, hoz⟩
  | .first q z, g => by
      simp only [EffI.run]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · rename_i hz0
        refine keeps_trans _ _ _ (keeps_of_map _ _ (entZ_idz _ _ _).symm) ?_
        intro o ho hoz
        unfold moveFirst at ho; split at ho
        · exact ⟨o, ho, rfl, hoz⟩
        · rename_i r hr
          rcases firstTo_mem _ z g.fresh g.objs r hr o ho with ho | ho
          · exact ⟨o, ho, rfl, hoz⟩
          · exact absurd (ho.symm.trans hoz) (fun e => hz0 (.inl e))
  | .move t z, g => by
      simp only [EffI.run]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · rename_i hz0
        refine keeps_trans _ _ _ (keeps_of_map _ _ (entZ_idz _ _ _).symm) ?_
        intro o ho hoz
        unfold moveFirst at ho; split at ho
        · exact ⟨o, ho, rfl, hoz⟩
        · rename_i r hr
          rcases firstTo_mem _ z g.fresh g.objs r hr o ho with ho | ho
          · exact ⟨o, ho, rfl, hoz⟩
          · exact absurd (ho.symm.trans hoz) (fun e => hz0 (.inl e))
  | .tap t on, g => by
      simp only [EffI.run, setTap]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · split
        · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
        · apply keeps_of_map
          exact (onObj_ids g t (fun x => { x with p := { x.p with tapped := on } }) (fun _ => ⟨rfl, rfl⟩)).symm
  | .attach a t, g => by
      simp only [EffI.run]; rcases attachG_cases g a t with e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g a _ (attachF_id g t)).symm
  | .attachP a q, g => by
      simp only [EffI.run]; rcases attachPG_cases g a q with e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g a _ (attachPF_id g q)).symm
  | .putOnto t h, g => putOnto_back g t h
  | .putOntoC t, g => putOnto_back g t (pickHost g t)
  | .control t pl, g => by
      simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      apply keeps_of_map
      exact (onObj_ids g t (fun x => { x with p := gainCtl { x.p with bctl := some (baseCtl x) } pl }) (fun x => ⟨gainCtl_id _ pl, rfl⟩)).symm
  | .desig t d on, g => keeps_of_map _ _ (onObj_ids g t (fun x => { x with p := desF d on x.p }) (fun x => ⟨desF_id d on x.p, rfl⟩)).symm
  | .destroy t rz, g => by
      rcases destroy_shape g t rz with e | e | ⟨z, h1, h2, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g t (destructionReplacement g) (fun _ => ⟨rfl, rfl⟩)).symm
      · exact moveBf_back g t z (by simp [h1, h2])
  | .sacrifice t rz, g => by
      rcases sacrifice_shape g t rz with e | ⟨z, h1, h2, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact moveBf_back g t z (by simp [h1, h2])
  | .animate t, g => keeps_of_map _ _ (onObj_ids g t animF animF_id).symm
  | .typeC _ _ _ _ _ _ _ _, g => keeps_of_map _ _ rfl
  | .joinAtk _ _ _, g => keeps_of_map _ _ rfl
  | .fromOut pl q z, g => by
      show Keeps (bringOut g pl q z) g
      rcases bringOut_cases g pl q z with e | ⟨c, rest, hz, _, _, _, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · intro o ho hoz
        simp only [finishOutsideEntry, List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · exact ⟨o, ho, rfl, hoz⟩
        · exact absurd hoz hz
  | .book f hf, g => keeps_of_map _ _ (congrArg (List.map _) (hf g).1.symm)
  | .gen f b hh _, g => keeps_of_map _ _ (genRun_idz f b hh g).symm
  | .lose _, _ => keeps_of_map _ _ rfl
  | .delay _ _ _ _ _, g => keeps_of_map _ _ rfl
  | .under e pl, g => by
      simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      refine keeps_trans _ _ _ ?_ (EffI.back e g)
      apply keeps_of_map
      exact (onObj_ids _ g.fresh (fun x => { x with p := gainCtl x.p pl }) (fun x => ⟨gainCtl_id x.p pl, rfl⟩)).symm
  | .bind e k, g => keeps_trans _ _ _ (EffI.back (k g.fresh) _) (EffI.back e g)
  | .seq a b, g => keeps_trans _ _ _ (EffI.back b _) (EffI.back a g)
  | .choose pl k imp d n f o, g => EffI.back (o (pickC g pl k imp d n f)) g
  | .look r k, g => EffI.back (k (r g)) g
  | .lookToken r k, g => EffI.back (k (r g)) g
  | .bottom pl q, g => by
      intro o mem stack
      obtain ⟨old, present, _, _, _, _, same⟩ := commitReorder_member _ _ _ _ (botObjs_perm g pl q) mem
      have equal : o = old := same (by rw [stack]; decide)
      exact ⟨old, present, by rw [equal], by simpa [equal] using stack⟩
  | .arrange pl q tp k depth, g => by
      intro o mem stack
      obtain ⟨old, present, _, _, _, _, same⟩ := commitReorder_member _ _ _ _ (arrObjs_perm g pl (q g) tp (k g) depth) mem
      have equal : o = old := same (by rw [stack]; decide)
      exact ⟨old, present, by rw [equal], by simpa [equal] using stack⟩
  | .draw pl, g => by
      simp only [EffI.run]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      split
      · intro o ho hoz
        unfold moveFirst at ho; split at ho
        · exact ⟨o, ho, rfl, hoz⟩
        · rename_i r hr
          rcases firstTo_mem _ .hand g.fresh g.objs r hr o ho with ho | ho
          · exact ⟨o, ho, rfl, hoz⟩
          · exact absurd (ho.symm.trans hoz) (by simp)
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩

theorem foldl_push_keep {τ} : ∀ (ws : List (Waiting τ)) (st : List τ) (x : τ),
    x ∈ st → x ∈ ws.foldl (fun st w => w.ab :: st) st
  | [], _, _, h => h
  | w :: ws, st, x, h => foldl_push_keep ws (w.ab :: st) x (List.mem_cons_of_mem _ h)

theorem v6_of_back (s s' : WG) (hb : Keeps s'.g s.g)
    (hst : ∀ x ∈ s.stack, isSpell x = true → x ∈ s'.stack) (h : Valid₆ s) : Valid₆ s' := by
  intro o ho hz
  obtain ⟨o0, ho0, hid, hz0⟩ := hb o ho hz
  have := hst _ (h o0 ho0 hz0) (by simp [isSpell])
  rw [hid] at this; exact this

theorem step_back (g : Game) : Keeps (Gm.step g) g := by
  intro o ho hz
  unfold Gm.step at ho; split at ho
  · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp ho
    exact ⟨old, run_stack_from _ _ _ old hOld hz, rfl, hz⟩
  · exact ⟨o, ho, rfl, hz⟩

theorem wstep_v6 (abil) (s : WG) (h : Valid₆ s) : Valid₆ (wstep abil s) := by
  unfold wstep; split
  · exact v6_of_back s _ (step_back s.g) (fun x hx _ => hx) h
  · exact h

theorem setPT_v6 (pt) (s : WG) (h : Valid₆ s) : Valid₆ { s with g := setPT pt s.g } := by
  intro o ho hz
  obtain ⟨x, hx, rfl⟩ := mem_setPT pt s.g o ho
  exact h x hx hz

theorem setTY_v6 (tf ty) (s : WG) (h : Valid₆ s) : Valid₆ { s with g := setTY tf ty s.g } := by
  intro o ho hz
  obtain ⟨x, hx, rfl⟩ := mem_setTY tf ty s.g o ho
  exact h x hx hz

theorem window_v6 (abil) (n active : Nat) (s : WG) (h : Valid₆ s) : Valid₆ (window (wsys abil) n active s) := by
  have hf := sbaFix_pres (wsys abil).toSBASys Valid₆
    (fun s hs => wstepL_pres abil Valid₆ (fun s h => setPT_v6 s.pt s h) (fun s h => setTY_v6 s.tyOf s.ty s h) (wstep_v6 abil) s hs) s h
  refine v6_of_back (sbaFix (wsys abil).toSBASys s) _ (fun o ho hz => by
    obtain ⟨y, hy, rfl⟩ := mem_setPT _ _ o ho; obtain ⟨x, hx, rfl⟩ := mem_setTY _ _ _ _ hy; exact ⟨x, hx, rfl, hz⟩) ?_ hf
  intro x hx _
  show x ∈ putWaiting ((wsys abil).orderKey (sbaFix (wsys abil).toSBASys s) n active) _ _
  exact foldl_push_keep _ _ x hx

theorem editG_v6 (f : GO → GO) (hf : Pure f) (c : CS) (h : Valid₆ c.ps.s) : Valid₆ (editG f c).ps.s := by
  refine v6_of_back c.ps.s _ ?_ (fun x hx _ => hx) h
  apply keeps_of_map
  show c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) = (c.ps.s.g.objs.map f).map (fun o => (o.p.id, o.zone))
  simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, (hf o).1, (hf o).2.1]

theorem damage_v6 (ds asg) (c : CS) (h : Valid₆ c.ps.s) : Valid₆ (setGame (damageStep c.ps.s.g ds asg) c).ps.s :=
  v6_of_back c.ps.s _ (keeps_of_map _ _ (runPrims_keeps_ids 0 _ _).1.symm) (fun x hx _ => hx) h

theorem tapAll_back (g : Game) (cs : List Nat) : Keeps (tapAll g cs) g := by
  induction cs generalizing g with
  | nil => exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  | cons i is ih => exact keeps_trans _ _ _ (ih _) (EffI.back (.tap i true) g)

theorem exhMark_back (g : Game) (pl src k : Nat) (b : Bool) : Keeps (exhMark g pl src k b) g :=
  keeps_of_map _ _ (by rw [exhMark_objs])

theorem crewRec_back (g : Game) (src : Nat) (a : Ab) (cs : List Nat) : Keeps (crewRec g src a cs) g :=
  keeps_of_map _ _ (by rw [(crewRec_objs g src a cs).1])

theorem sacAll_back : ∀ (l : List Nat) (g : Game), Keeps (sacAll g l) g
  | [], g => fun o ho hz => ⟨o, ho, rfl, hz⟩
  | i :: l, g => keeps_trans _ _ _ (sacAll_back l (sacSelf g i true)) (sacSelf_back g i true)

/-- R33 (b): exiling from a graveyard keeps every stack object -/
theorem exOne_back (g : Game) (pl i : Nat) : Keeps (moveFirst (exQ pl i) .exile g) g := by
  intro o ho hz
  unfold moveFirst at ho; split at ho
  · exact ⟨o, ho, rfl, hz⟩
  · rename_i r hr
    rcases firstTo_tok _ _ _ _ r hr o ho with ho | ⟨hz', _⟩
    · exact ⟨o, ho, rfl, hz⟩
    · rw [hz'] at hz; cases hz

theorem exGy_back (pl : Nat) : ∀ (l : List Nat) (g : Game), Keeps (exGy pl g l) g
  | [], g => fun o ho hz => ⟨o, ho, rfl, hz⟩
  | i :: l, g => keeps_trans _ _ _ (exGy_back pl l _) (exOne_back g pl i)

/-- item 3 (R32): the generic cost part keeps every object (by id and zone) -/
theorem xPay_back (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) : Keeps (xPay a pl src cs g) g := by
  obtain ⟨f, e, hf⟩ := xPay_shape a pl src cs g; rw [e]
  apply keeps_of_map; simp only [List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (hf o).1, (hf o).2.1]

/-- W2c: the activation cost's move of the card itself (discard, exile from the graveyard, or none) keeps every stack object -/
theorem selfCost_back (a : Ab) (g : Game) (pl src : Nat) : Keeps (selfCost a g pl src) g := by
  intro o ho hz
  unfold selfCost at ho; split at ho
  · exact ⟨o, ho, rfl, hz⟩
  split at ho
  · exact ⟨o, ho, rfl, hz⟩
  rename_i z hz0
  have hzz := Game.sourceCostZ_allowed _ _ _ _ hz0 (by unfold selfZ; split <;> simp)
  change o ∈ (moveActivationSource _ _ _).objs at ho
  rcases moveActivationSource_cases g (selfQ a pl src) z with same | moved | ⟨source, _, _, entered⟩
  · rw [same] at ho
    exact ⟨o, ho, rfl, hz⟩
  · rw [moved] at ho
    unfold moveFirst at ho
    split at ho
    · exact ⟨o, ho, rfl, hz⟩
    · rename_i result event
      rcases firstTo_tok _ _ _ _ result event o ho with old | ⟨dest, _⟩
      · exact ⟨o, old, rfl, hz⟩
      · exact (hzz.1 (dest.symm.trans hz)).elim
  · rw [entered] at ho
    change o ∈ (toBf (activationEntryInput g source) source).objs at ho
    unfold toBf at ho
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨old, _⟩ | rfl
    · exact ⟨o, old, rfl, hz⟩
    · cases hz

theorem activate_v6 (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Valid₆ c.ps.s) :
    Valid₆ (activate abil m c pl src k cs).ps.s :=
by
  refine activate_ind abil m c pl src k cs (fun r => Valid₆ r.ps.s) h ?_ ?_
  · rcases handAct_cases abil m c pl src k with e2 | ⟨a, p', e2⟩ <;> rw [e2]
    · exact h
    · exact v6_of_back c.ps.s _ (selfCost_back _ _ _ _) (fun x hx _ => List.mem_cons_of_mem _ hx) h
  · intro a g0 p' hq
    obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
    have hk0 : Keeps { c.ps.s.g with pctr := f } c.ps.s.g := fun o ho hz => ⟨o, ho, rfl, hz⟩
    dsimp only [actTail]
    split
    · exact v6_of_back c.ps.s _ (keeps_trans _ _ _ (xPay_back _ _ _ _ _) <| keeps_trans _ _ _ (crewRec_back _ _ _ _) <| keeps_trans _ _ _ (exhMark_back _ _ _ _ _) <| keeps_trans _ _ _ (sacAll_back _ _) <| keeps_trans _ _ _ (sacSelf_back _ _ _) (keeps_trans _ _ _ (loyG_back _ _ _) (keeps_trans _ _ _ (keeps_trans _ _ _ (tapAll_back _ _) (EffI.back (.tap src true) _)) hk0))) (fun x hx _ => List.mem_cons_of_mem _ hx) h
    · split
      · exact v6_of_back c.ps.s _ (keeps_trans _ _ _ (xPay_back _ _ _ _ _) <| keeps_trans _ _ _ (crewRec_back _ _ _ _) <| keeps_trans _ _ _ (exhMark_back _ _ _ _ _) <| keeps_trans _ _ _ (sacAll_back _ _) <| keeps_trans _ _ _ (sacSelf_back _ _ _) (keeps_trans _ _ _ (loyG_back _ _ _) (keeps_trans _ _ _ (keeps_trans _ _ _ (tapAll_back _ _) (EffI.back (.tap src false) _)) hk0))) (fun x hx _ => List.mem_cons_of_mem _ hx) h
      · exact v6_of_back c.ps.s _ (keeps_trans _ _ _ (xPay_back _ _ _ _ _) <| keeps_trans _ _ _ (crewRec_back _ _ _ _) <| keeps_trans _ _ _ (exhMark_back _ _ _ _ _) <| keeps_trans _ _ _ (sacAll_back _ _) <| keeps_trans _ _ _ (sacSelf_back _ _ _) (keeps_trans _ _ _ (loyG_back _ _ _) (keeps_trans _ _ _ (tapAll_back _ _) hk0))) (fun x hx _ => List.mem_cons_of_mem _ hx) h

end CR.GameValidStack

import CR.Game
import CR.Turn
import CR.GameActivate
import CR.GameCards
import CR.GameCast
import CR.GameCombatStep
import CR.GameAttach
import CR.GameMove
import CR.GamePass
import CR.GameSpell
import CR.GameTap
import CR.GameToken
import CR.PrepareOne
import CR.GameValidP1
import CR.GameValidP2
import CR.Visibility
import CR.DmgLoop
import CR.StickerClock
import CR.PileOrder
-- part 3 of CR.GameValid (lines 485-715 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValid
open CR.Gm CR.SB

/-- 608.2d: the option pl's choice k selects in g: their pick (Game.picks, a loop input) if it
is in range and possible now (or impossibility is allowed, 701.55b); otherwise the first
possible option; d if none is possible -/
def pickC (g : Game) (pl k : Nat) (imp : Bool) (d n : Nat) (f : Game → Nat → Bool) : Nat :=
  if g.picks (pl, k) < n && (imp || f g (g.picks (pl, k))) then g.picks (pl, k)
  else ((List.range n).find? (f g)).getD d

/-- 401.4: the library cards of pl with q moved to the bottom (end of the object list = bottom),
ordered by the random key; every other object keeps its place -/
def botObjs (g : Game) (pl : Nat) (q : GO → Bool) : List GO :=
  g.objs.filter (fun o => !(isZ .library pl o && q o)) ++
    (g.objs.filter (fun o => isZ .library pl o && q o)).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id))

theorem botObjs_perm (g : Game) (pl : Nat) (q : GO → Bool) : (botObjs g pl q).Perm g.objs := by
  unfold botObjs
  refine ((List.mergeSort_perm _ _).append_left _).trans ?_
  refine List.perm_append_comm.trans ?_
  have := List.filter_append_perm (fun o => isZ .library pl o && q o) g.objs
  simpa using this

theorem botObjs_mem (g : Game) (pl : Nat) (q : GO → Bool) (o : GO) : o ∈ botObjs g pl q ↔ o ∈ g.objs :=
  (botObjs_perm g pl q).mem_iff

/-- W1 (EffI.arrange): pl's library cards with q, in the chosen order (key, lower first) -/
def arrSel (g : Game) (pl : Nat) (q : GO → Bool) (key : Nat → Nat) : List GO :=
  (g.objs.filter (fun o => isZ .library pl o && q o)).mergeSort (fun a b => decide (key a.p.id ≤ key b.p.id))

/-- The number of entries to pass to reach a given depth in one
player's library. Other zones and libraries do not count toward that depth. -/
def libraryPrefix (pl : Nat) : List GO → Nat → Nat
  | _, 0 => 0
  | [], _ => 0
  | o :: rest, depth + 1 =>
      libraryPrefix pl rest (if isZ .library pl o then depth else depth + 1) + 1

/-- Put the selected cards after the requested number of remaining cards
in this library, or at the bottom. The other objects keep their order. -/
def arrObjs (g : Game) (pl : Nat) (q : GO → Bool) (top : Bool) (key : Nat → Nat)
    (depth : Nat := 0) : List GO :=
  let rest := g.objs.filter (fun o => !(isZ .library pl o && q o))
  let chosen := arrSel g pl q key
  if top then CR.Pile.putAt rest (libraryPrefix pl rest depth) chosen else rest ++ chosen

theorem arrObjs_perm (g : Game) (pl : Nat) (q : GO → Bool) (top : Bool) (key : Nat → Nat)
    (depth : Nat := 0) : (arrObjs g pl q top key depth).Perm g.objs := by
  have select : (arrSel g pl q key).Perm (g.objs.filter (fun o => isZ .library pl o && q o)) :=
    List.mergeSort_perm _ _
  have front : (arrSel g pl q key ++ g.objs.filter (fun o => !(isZ .library pl o && q o))).Perm g.objs :=
    (select.append_right _).trans (List.filter_append_perm _ _)
  unfold arrObjs
  split
  · exact (CR.Pile.putAt_perm _ _ _ _ List.Perm.rfl).trans front
  · exact List.perm_append_comm.trans front

theorem arrObjs_mem (g : Game) (pl : Nat) (q : GO → Bool) (top : Bool) (key : Nat → Nat) (o : GO)
    (depth : Nat := 0) : o ∈ arrObjs g pl q top key depth ↔ o ∈ g.objs :=
  (arrObjs_perm g pl q top key depth).mem_iff

/-- 701.20d: any explicitly reordered public card gets a new identity
without a zone move. Private looks alone do not make a card revealed. -/
def reorderRevealed (g : Game) (q : GO → Bool) (o : GO) : Bool :=
  o.zone == .library && q o &&
    (g.rvl.contains (o.p.id, none) || CR.Visibility.topVisible g (o.owner + 1) o)

def renewLibraryIds (g : Game) (q : GO → Bool) : Nat → List GO → List GO × Nat
  | fresh, [] => ([], fresh)
  | fresh, o :: os =>
    if reorderRevealed g q o then
      let rest := renewLibraryIds g q (fresh + 1) os
      ({ o with p := { o.p with id := fresh, ts := fresh } } :: rest.1, rest.2)
    else
      let rest := renewLibraryIds g q fresh os
      (o :: rest.1, rest.2)

def commitReorder (g : Game) (q : GO → Bool) (ordered : List GO) : Game :=
  let renamed := renewLibraryIds g q g.fresh ordered
  { g with objs := renamed.1, fresh := renamed.2 }

/-- The first selected public card in the reordered list takes the next
available identity without changing its library or printed name. -/
theorem reorderPublicHead (g : Game) (q : GO → Bool) (o : GO) (rest : List GO)
    (revealed : reorderRevealed g q o = true) :
    (commitReorder g q (o :: rest)).objs.head? =
      some { o with p := { o.p with id := g.fresh, ts := g.fresh } } := by
  simp [commitReorder, renewLibraryIds, revealed]

theorem renewLibraryIds_old (g : Game) (q : GO → Bool) :
    ∀ (start : Nat) (ordered : List GO) (o : GO),
      o ∈ (renewLibraryIds g q start ordered).1 → o.p.id < start → o ∈ ordered
  | _, [], _, h, _ => by simp [renewLibraryIds] at h
  | start, head :: rest, o, h, old => by
    simp only [renewLibraryIds] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | tail
      · exact False.elim (Nat.lt_irrefl _ old)
      · exact List.mem_cons_of_mem _ (renewLibraryIds_old g q (start + 1) rest o tail (by omega))
    · rcases List.mem_cons.mp h with rfl | tail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (renewLibraryIds_old g q start rest o tail old)

theorem renewLibraryIds_fresh (g : Game) (q : GO → Bool) :
    ∀ (start : Nat) (ordered : List GO), start ≤ (renewLibraryIds g q start ordered).2
  | _, [] => Nat.le_refl _
  | start, head :: rest => by
    unfold renewLibraryIds
    split
    · exact Nat.le_trans (Nat.le_succ _) (renewLibraryIds_fresh g q (start + 1) rest)
    · exact renewLibraryIds_fresh g q start rest

theorem renewLibraryIds_valid (g : Game) (q : GO → Bool) :
    ∀ (start : Nat) (ordered : List GO),
      (∀ o ∈ ordered, o.p.id < start) → (ordered.map (·.p.id)).Nodup →
      (∀ o ∈ (renewLibraryIds g q start ordered).1, o.p.id < (renewLibraryIds g q start ordered).2) ∧
        ((renewLibraryIds g q start ordered).1.map (·.p.id)).Nodup
  | _, [], _, _ => by simp [renewLibraryIds]
  | start, head :: rest, bounded, unique => by
    obtain ⟨headUnique, tailUnique⟩ := List.nodup_cons.mp unique
    have tailBound (o : GO) (h : o ∈ rest) := bounded o (List.mem_cons_of_mem head h)
    have headBound := bounded head List.mem_cons_self
    unfold renewLibraryIds
    split
    · obtain ⟨restBound, restUnique⟩ :=
        renewLibraryIds_valid g q (start + 1) rest (fun o h => by have := tailBound o h; omega) tailUnique
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, restUnique⟩⟩
      · intro o h
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (renewLibraryIds_fresh g q _ _)
        · exact restBound o h
      · intro repeated
        obtain ⟨o, mem, id⟩ := List.mem_map.mp repeated
        change o.p.id = start at id
        have old := renewLibraryIds_old g q (start + 1) rest o mem (by rw [id]; omega)
        have := tailBound o old
        omega
    · obtain ⟨restBound, restUnique⟩ := renewLibraryIds_valid g q start rest tailBound tailUnique
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, restUnique⟩⟩
      · intro o h
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.lt_of_lt_of_le headBound (renewLibraryIds_fresh g q _ _)
        · exact restBound o h
      · intro repeated
        obtain ⟨o, mem, id⟩ := List.mem_map.mp repeated
        change o.p.id = head.p.id at id
        have old := renewLibraryIds_old g q start rest o mem (by rw [id]; exact headBound)
        exact headUnique (List.mem_map.mpr ⟨o, old, id⟩)

theorem commitReorder_valid (g : Game) (q : GO → Bool) (ordered : List GO)
    (permutation : ordered.Perm g.objs) (valid : Valid12 g) :
    Valid12 (commitReorder g q ordered) :=
  renewLibraryIds_valid g q g.fresh ordered (fun o h => valid.1 o (permutation.mem_iff.mp h))
    ((permutation.map (fun o : GO => o.p.id)).nodup_iff.mpr valid.2)

theorem renewLibraryIds_origin (g : Game) (q : GO → Bool) :
    ∀ (start : Nat) (ordered : List GO) (o : GO), o ∈ (renewLibraryIds g q start ordered).1 →
      ∃ old ∈ ordered, o.zone = old.zone ∧ o.token = old.token ∧ o.owner = old.owner ∧ o.p.ctrl = old.p.ctrl ∧
        (o.zone ≠ .library → o = old)
  | _, [], _, h => by simp [renewLibraryIds] at h
  | start, head :: rest, o, h => by
    simp only [renewLibraryIds] at h
    split at h
    · rename_i selected
      rcases List.mem_cons.mp h with rfl | tail
      · simp only [reorderRevealed, Bool.and_eq_true, beq_iff_eq] at selected
        exact ⟨head, List.mem_cons_self .., rfl, rfl, rfl, rfl, fun absent => False.elim (absent selected.1.1)⟩
      · obtain ⟨old, mem, facts⟩ := renewLibraryIds_origin g q (start + 1) rest o tail
        exact ⟨old, List.mem_cons_of_mem _ mem, facts⟩
    · rcases List.mem_cons.mp h with rfl | tail
      · exact ⟨o, List.mem_cons_self .., rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · obtain ⟨old, mem, facts⟩ := renewLibraryIds_origin g q start rest o tail
        exact ⟨old, List.mem_cons_of_mem _ mem, facts⟩

theorem renewLibraryIds_other (g : Game) (q : GO → Bool) (o : GO) (outside : o.zone ≠ .library) :
    ∀ (start : Nat) (ordered : List GO), o ∈ ordered → o ∈ (renewLibraryIds g q start ordered).1
  | _, [], h => by simp at h
  | start, head :: rest, h => by
    unfold renewLibraryIds
    split
    · rename_i selected
      rcases List.mem_cons.mp h with rfl | tail
      · simp [reorderRevealed, outside] at selected
      · exact List.mem_cons_of_mem _ (renewLibraryIds_other g q o outside (start + 1) rest tail)
    · rcases List.mem_cons.mp h with rfl | tail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (renewLibraryIds_other g q o outside start rest tail)

/-- A reorder changes neither the order nor the multiplicity of any
property independent of identity and timestamp. -/
theorem renewLibraryIds_map {α : Type} (g : Game) (q : GO → Bool) (f : GO → α)
    (unchanged : ∀ o id, f { o with p := { o.p with id, ts := id } } = f o) :
    ∀ (start : Nat) (ordered : List GO),
      (renewLibraryIds g q start ordered).1.map f = ordered.map f
  | _, [] => rfl
  | start, head :: rest => by
    unfold renewLibraryIds
    split
    · simp only [List.map_cons, unchanged, renewLibraryIds_map g q f unchanged (start + 1) rest]
    · simp only [List.map_cons, renewLibraryIds_map g q f unchanged start rest]

theorem renewLibraryIds_noReveals (g : Game) (q : GO → Bool) :
    ∀ (start : Nat) (ordered : List GO), (∀ o ∈ ordered, reorderRevealed g q o = false) →
      renewLibraryIds g q start ordered = (ordered, start)
  | _, [], _ => rfl
  | start, head :: rest, hidden => by
    simp only [renewLibraryIds, hidden head (List.mem_cons_self ..), Bool.false_eq_true, ite_false]
    rw [renewLibraryIds_noReveals g q start rest (fun o h => hidden o (List.mem_cons_of_mem _ h))]

theorem commitReorder_member (g : Game) (q : GO → Bool) (ordered : List GO) (o : GO)
    (permutation : ordered.Perm g.objs) (mem : o ∈ (commitReorder g q ordered).objs) :
    ∃ old ∈ g.objs, o.zone = old.zone ∧ o.token = old.token ∧ o.owner = old.owner ∧ o.p.ctrl = old.p.ctrl ∧
      (o.zone ≠ .library → o = old) := by
  obtain ⟨old, present, facts⟩ := renewLibraryIds_origin g q g.fresh ordered o mem
  exact ⟨old, permutation.mem_iff.mp present, facts⟩

theorem commitReorder_keep (g : Game) (q : GO → Bool) (ordered : List GO) (o : GO)
    (permutation : ordered.Perm g.objs) (mem : o ∈ g.objs) (outside : o.zone ≠ .library) :
    o ∈ (commitReorder g q ordered).objs :=
  renewLibraryIds_other g q o outside g.fresh ordered (permutation.mem_iff.mpr mem)

theorem commitReorder_hidden (g : Game) (q : GO → Bool) (ordered : List GO)
    (permutation : ordered.Perm g.objs) (hidden : ∀ o ∈ g.objs, reorderRevealed g q o = false) :
    commitReorder g q ordered = { g with objs := ordered } := by
  unfold commitReorder
  rw [renewLibraryIds_noReveals g q g.fresh ordered (fun o h => hidden o (permutation.mem_iff.mp h))]

/-- Condition for the older permutation lemmas about object identities.
The arrangement itself is also available while cards are revealed. -/
def NoPublicLibrary (g : Game) : Prop :=
  g.ext CR.Visibility.topVisibilityTag = [] ∧
    ∀ o ∈ g.objs, o.zone = .library → (o.p.id, none) ∉ g.rvl

theorem noPublicLibrary_permutation (g : Game) (ordered : List GO)
    (permutation : ordered.Perm g.objs) (hidden : NoPublicLibrary g) :
    NoPublicLibrary { g with objs := ordered } :=
  ⟨hidden.1, fun o mem zone => hidden.2 o (permutation.mem_iff.mp mem) zone⟩

theorem reorderRevealed_private (g : Game) (q : GO → Bool) (o : GO)
    (hidden : NoPublicLibrary g) (mem : o ∈ g.objs) : reorderRevealed g q o = false := by
  by_cases zone : o.zone = .library
  · simp [reorderRevealed, zone, hidden.2 o mem zone, CR.Visibility.topVisible,
      CR.Visibility.observedTop, CR.Visibility.topAccess, hidden.1]
  · simp [reorderRevealed, zone]

theorem commitReorder_private (g : Game) (q : GO → Bool) (ordered : List GO)
    (permutation : ordered.Perm g.objs) (hidden : NoPublicLibrary g) :
    commitReorder g q ordered = { g with objs := ordered } :=
  commitReorder_hidden g q ordered permutation (fun o mem => reorderRevealed_private g q o hidden mem)

/-- 701.21a + 122.1h: sacrifice permanent t: to its owner's graveyard, or exile with a finality
counter; indestructible and shield counters do not stop it -/
def sacG (g : Game) (t : Nat) : Game :=
  match findBf g t with
  | some o => moveBf g t (finZ o)
  | none => g

/-- 122.1c: the shield replacement as an object update (removes one shield counter) -/
def shF (x : GO) : GO := { x with p := { x.p with ctrs := x.p.ctrs.erase SB.CK.shield } }

theorem shieldOff_eq (g : Game) (t : Nat) : shieldOff g t = onObj g t shF := rfl

theorem repOff_eq (g : Game) (t : Nat) : repOff g t = onObj g t (destructionReplacement g) := rfl

/-- 614.6 then 122.1h (616.1 order as Game.dieZ, OWN CALL HOLES-FILLED): the replacement rz rewrites the graveyard
destination first; a finality counter then sends a permanent still headed for the graveyard to exile -/
def finAfter (o : GO) (z : Zone) : Zone := if z = .graveyard then finZ o else z

/-- 701.8a destroy with a 614.6 zone replacement rz (rz = id: Gm.destroy). Effects never put a permanent onto
the stack or outside the game (as EffI.leave): such a replaced destination does nothing -/
def destroyZ (g : Game) (t : Nat) (rz : Zone → Zone) : Game :=
  match findBf g t with
  | some o => if o.p.has SB.Flag.indestr then g
              else if regenerationShieldApplies g o || o.p.ctrs.contains SB.CK.shield then repOff g t   -- W1: 701.19a regeneration or 122.1c shield (dRep)
              else if finAfter o (rz .graveyard) = .stack ∨ finAfter o (rz .graveyard) = .outside then g
              else StickerClock.renewMoved g (moveBf g t (finAfter o (rz .graveyard)))
  | none => g

/-- 701.21a sacrifice with a 614.6 zone replacement rz (rz = id: sacG) -/
def sacZ (g : Game) (t : Nat) (rz : Zone → Zone) : Game :=
  match findBf g t with
  | some o => if finAfter o (rz .graveyard) = .stack ∨ finAfter o (rz .graveyard) = .outside then g
              else StickerClock.renewMoved g (moveBf g t (finAfter o (rz .graveyard)))
  | none => g

theorem finAfter_id (o : GO) : finAfter o (id .graveyard) = finZ o := by simp [finAfter]

theorem finZ_ne (o : GO) : finZ o ≠ .stack ∧ finZ o ≠ .outside := by unfold finZ; split <;> simp

theorem destroyZ_id (g : Game) (t : Nat) :
    destroyZ g t id = StickerClock.renewMoved g (Gm.destroy g t) := by
  unfold destroyZ Gm.destroy
  cases findBf g t with
  | none => exact (StickerClock.renewMoved_same g g rfl).symm
  | some o =>
    simp only [finAfter_id, (finZ_ne o).1, (finZ_ne o).2, or_false, ite_false]
    split
    · exact (StickerClock.renewMoved_same g g rfl).symm
    · split
      · exact (StickerClock.renewMoved_same g (repOff g t) rfl).symm
      · rfl

theorem sacZ_id (g : Game) (t : Nat) :
    sacZ g t id = StickerClock.renewMoved g (sacG g t) := by
  unfold sacZ sacG
  cases findBf g t with
  | none => exact (StickerClock.renewMoved_same g g rfl).symm
  | some o => simp [finAfter, (finZ_ne o).1, (finZ_ne o).2]

theorem finZ_cases (o : GO) : finZ o = .graveyard ∨ finZ o = .exile := by
  unfold finZ; split <;> simp

/-- 702.26e: a resolution effect's set of ordinary permanent
subjects excludes objects that are phased out when the effect starts. -/
def phasedEffectTarget (g : Game) (target : Nat) : Bool :=
  (g.objs.map (fun o => (o.p.id, o.zone))).any fun (id, zone) => id == target && zone == .phased

/-- 400.4a and 708.3: the prospective face-down permanent is eligible
to enter regardless of the card types printed on its face. -/
def canMoveCardIn (g : Game) (z : Zone) (o : GO) : Bool :=
  if z == .battlefield && g.down.any (·.1 == g.fresh) then !fixd o else canMoveCard z o

@[simp] theorem canMoveCardIn_other (g : Game) (z : Zone) (o : GO) (other : z ≠ .battlefield) :
    canMoveCardIn g z o = canMoveCard z o := by
  simp [canMoveCardIn, other]

theorem canMoveCardIn_faceUp (g : Game) (o : GO)
    (up : g.down.any (·.1 == g.fresh) = false) :
    canMoveCardIn g .battlefield o = nbfx .battlefield o := by
  simp [canMoveCardIn, canMoveCard, up]

def EffI.run : EffI → Game → Game
  | .prims src ps, g => runPrims src g ps
  | .primsK src ps, g => ps.foldl (primD (srcOf g src) src) g
  | .leave t z, g => if z = .stack ∨ z = .outside then g else StickerClock.renewMoved g (moveBf g t z)          -- effects never put objects onto the stack (only casting/copying does) nor outside the game (400.11b, GAPS 284)
  | .token p, g => create g p
  | .tokenOf pk, g => match pk g with | some p => create g p | none => g
  | .first q z, g => if z = .stack ∨ z = .outside then g else
      let query := fun o => o.zone != .stack && (nbfx z o && q o)
      StickerClock.renewSelected query z g (entZ z g (moveFirst query z g))   -- 400.4a; never pulls a spell off the stack
  | .move t z, g => if z = .stack ∨ z = .outside then g else
      StickerClock.renewMoved g (entZ z g (moveFirst (fun o => o.zone != .stack && (canMoveCardIn g z o && o.p.id == t)) z g))
  | .tap t on, g => setTap g t on
  | .control t pl, g => if liveP g pl = false ∨ phasedEffectTarget g t = true then g else { onObj g t (fun x => { x with p := gainCtl { x.p with bctl := some (baseCtl x) } pl }) with ctleffs := g.ctleffs ++ [(t, pl, .game)] }   -- 800.4b (R111): never to a player who left   -- 613.1b: also a layer-2 record (611.2a: no stated end)
  | .animate t, g => { onObj g t animF with teffs := if phasedEffectTarget g t then g.teffs
      else g.teffs ++ [(t, false, 0, true, [], true, fun _ => false)] }   -- also a layer-4 entry, so crew keeps its timestamp (613.7)
  | .typeC t st c cr sb e q dr, g =>
      let hidden := phasedEffectTarget g t
      { g with
        teffs := if hidden then g.teffs else g.teffs ++ [(t, st, c, cr, sb, e, dr)]
        pteffs := if hidden then g.pteffs else g.pteffs ++ (q.map (fun v => (t, v.1, v.2, e))).toList }
  | .fromOut pl q z, g => bringOut g pl q z
  | .joinAtk t k n, g => { g with joinAtk := g.joinAtk ++ [(t, k, n)] }
  | .desig t d on, g => onObj g t (fun x => { x with p := desF d on x.p })
  | .book f _, g => f g
  | .gen h b _ _, g => genRun h b g
  | .lose w, g => loseRun w g
  | .delay s c k l p, g => { g with dnew := g.dnew ++ [{ ctrl := c, src := s, k := k, dur := l.dur, ref := l.ref, born := g.evs.length, pat := p, tag := g.cleanups }] }
  | .attach a t, g => attachG g a t
  | .attachP a q, g => attachPG g a q
  | .putOnto t h, g => Gm.putOnto g t h
  | .putOntoC t, g => Gm.putOnto g t (pickHost g t)
  | .under e pl, g => if liveP g pl = false then g else onObj (e.run g) g.fresh (fun x => { x with p := gainCtl x.p pl })   -- new object id = old counter
  | .bind e k, g => (k g.fresh).run (e.run g)
  | .seq a b, g => b.run (a.run g)
  | .choose pl k imp d n f o, g => (o (pickC g pl k imp d n f)).run g
  | .destroy t rz, g => destroyZ g t rz
  | .sacrifice t rz, g => sacZ g t rz
  | .look r k, g => (k (r g)).run g
  | .lookToken r k, g => (k (r g)).run g
  | .prepareCopy source profile, g => PrepareOne.ensureCopy profile g source
  | .offerCopy player source, g => offerFreeCopyRun g player source
  | .emblem pl, g => emblemG g pl
  | .bottom pl q, g => commitReorder g (fun o => isZ .library pl o && q o) (botObjs g pl q)
  | .arrange pl q tp k depth, g =>
    commitReorder g (fun o => isZ .library pl o && q g o) (arrObjs g pl (q g) tp (k g) depth)
  | .draw pl, g => if !liveP g pl then g else if g.objs.any (isZ .library pl) then drawEvG pl (moveFirst (fun o => o.zone != .stack && (nbf .hand o && isZ .library pl o)) .hand g) else drewG g pl   -- R36 GAPS 345: 121.1 a draw emits its own event

theorem bottom_private (g : Game) (pl : Nat) (q : GO → Bool) (hidden : NoPublicLibrary g) :
    (EffI.bottom pl q).run g = { g with objs := botObjs g pl q } :=
  commitReorder_private _ _ _ (botObjs_perm g pl q) hidden

theorem arrange_private (g : Game) (pl : Nat) (q : Game → GO → Bool) (top : Bool)
    (key : Game → Nat → Nat) (hidden : NoPublicLibrary g) (depth : Nat := 0) :
    (EffI.arrange pl q top key depth).run g = { g with objs := arrObjs g pl (q g) top (key g) depth } :=
  commitReorder_private _ _ _ (arrObjs_perm g pl (q g) top (key g) depth) hidden

theorem arrange_none (g : Game) (pl : Nat) (q : Game → GO → Bool) (top : Bool) (key : Game → Nat → Nat)
    (selected : ∀ o ∈ g.objs, q g o = false) (depth : Nat := 0) : (EffI.arrange pl q top key depth).run g = g := by
  have ordered := arrObjs_perm g pl (q g) top (key g) depth
  rw [EffI.run, commitReorder_hidden _ _ _ ordered (fun o mem => by simp [reorderRevealed, selected o mem])]
  have none : arrSel g pl (q g) (key g) = [] := by
    have empty : g.objs.filter (fun o => isZ .library pl o && q g o) = [] :=
      List.filter_eq_nil_iff.mpr (fun o mem => by simp [selected o mem])
    simp [arrSel, empty]
  have all : g.objs.filter (fun o => !(isZ .library pl o && q g o)) = g.objs :=
    List.filter_eq_self.mpr (fun o mem => by simp [selected o mem])
  cases top <;> simp only [arrObjs, CR.Pile.putAt, Bool.false_eq_true, ite_false, ite_true,
    none, all, List.append_nil, List.nil_append, List.take_append_drop]

/-- the loop's destroy (701.8a) is one of: nothing (702.12b indestructible, or gone), the
shield replacement (122.1c), or a battlefield move to the graveyard or exile (122.1h) -/
theorem destroy_shape (g : Game) (t : Nat) (rz : Zone → Zone := id) :
    (EffI.destroy t rz).run g = g ∨ (EffI.destroy t rz).run g = repOff g t ∨
      ∃ z, z ≠ .stack ∧ z ≠ .outside ∧ (EffI.destroy t rz).run g = StickerClock.renewMoved g (moveBf g t z) := by
  simp only [EffI.run, destroyZ]
  split
  · split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · split
        · exact .inl rfl
        · rename_i hz; exact .inr (.inr ⟨_, fun e => hz (.inl e), fun e => hz (.inr e), rfl⟩)
  · exact .inl rfl

/-- the loop's sacrifice (701.21a) is nothing (gone) or a battlefield move to the graveyard or
exile (122.1h) -/
theorem sacrifice_shape (g : Game) (t : Nat) (rz : Zone → Zone := id) :
    (EffI.sacrifice t rz).run g = g ∨
      ∃ z, z ≠ .stack ∧ z ≠ .outside ∧ (EffI.sacrifice t rz).run g = StickerClock.renewMoved g (moveBf g t z) := by
  simp only [EffI.run, sacZ]
  split
  · split
    · exact .inl rfl
    · rename_i hz; exact .inr ⟨_, fun e => hz (.inl e), fun e => hz (.inr e), rfl⟩
  · exact .inl rfl

/-- R30 (GAPS 334): the discard-this-card cost is the loop's own "discard" instruction
(EffI.first to the graveyard, 701.9a) on the source card in its owner's hand -/
def discQ (pl src : Nat) (o : GO) : Bool := o.p.id == src && isZ .hand pl o

theorem discSelf_run (g : Game) (pl src : Nat) (hc : g.sourceCostZ src .graveyard = some .graveyard) : discSelf g pl src = recordDiscard g ((EffI.first (discQ pl src) .graveyard).run g) pl src := by
  simp only [EffI.run]; rw [if_neg (by simp), entZ_other _ _ _ (by decide)]
  rw [StickerClock.renewSelected_hidden_source]
  · unfold discSelf; simp only [hc, moveActivationSource_other _ _ .graveyard (by decide) (by decide)]; congr 2; funext o; unfold discQ isZ nbfx fixd nbf; generalize (o.p.id == src) = a; generalize (holderOf o == pl) = b; generalize o.p.nontrad = c; generalize o.p.nonperm = d; cases o.zone <;> cases o.token <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · intro o h; simp only [Bool.and_eq_true, discQ, isZ, beq_iff_eq] at h
    rw [h.2.2.2.1]; rfl

/-- R8 core item 5: the keyword-aware damage of card effects keeps ids, zones, tokens, the id counter, outside,
control effects and cast permissions -/
theorem primsK_dk (src : Nat) (ps : List Prim) (g : Game) : DKeeps g ((EffI.primsK src ps).run g) :=
  foldl_dkeeps _ (fun h q => primD_dkeeps _ _ h q) ps g

private theorem attachStamped_valid (g : Game) (a : Nat) (f : GO → GO)
    (keep : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) (h : Valid12 g) :
    Valid12 (attachStamped g a f) :=
  transfer_fresh_le (onObj g a f) _ rfl (Nat.le_trans (Nat.le_succ g.fresh) (attachStamped_fresh g a f)) (onObj_valid g a f keep h)

theorem EffI.valid : ∀ (e : EffI) (g : Game), Valid12 g → Valid12 (e.run g)
  | .prims src ps, g, h => runPrims_valid src ps g h
  | .primsK src ps, g, h => transfer_fresh_le g _ (foldl_dkeeps _ (fun h q => primD_dkeeps _ _ h q) ps g).ids (foldl_dkeeps _ (fun h q => primD_dkeeps _ _ h q) ps g).fresh h
  | .leave t z, g, h => by
      simp only [EffI.run]
      split
      · exact h
      · exact transfer_fresh_le (moveBf g t z) (StickerClock.renewMoved g (moveBf g t z)) rfl
          (StickerClock.renewMoved_fresh_le _ _) (moveBf_valid g t z h)
  | .token p, g, h => create_valid g p h
  | .tokenOf pk, g, h => by simp only [EffI.run]; split; exact create_valid g _ h; exact h
  | .first q z, g, h => by
      simp only [EffI.run]; split
      · exact h
      · let query := fun o : GO => o.zone != .stack && (nbfx z o && q o)
        let moved := entZ z g (moveFirst query z g)
        exact transfer_fresh_le moved _ rfl (StickerClock.renewSelected_fresh_le query z g moved)
          (entZ_valid _ _ _ (moveFirst_valid _ z g h))
  | .draw pl, g, h => by simp only [EffI.run]; split; exact h; split; exact moveFirst_valid _ _ g h; exact h
  | .move t z, g, h => by
      simp only [EffI.run]
      split
      · exact h
      · let moved := entZ z g (moveFirst (fun o => o.zone != .stack && (canMoveCardIn g z o && o.p.id == t)) z g)
        exact transfer_fresh_le moved (StickerClock.renewMoved g moved) rfl
          (StickerClock.renewMoved_fresh_le g moved) (entZ_valid _ _ _ (moveFirst_valid _ z g h))
  | .tap t on, g, h => setTap_valid g t on h
  | .control t pl, g, h => by simp only [EffI.run]; split; exact h; exact onObj_valid g t _ (fun x => ⟨gainCtl_id _ pl, rfl⟩) h
  | .desig t d on, g, h => onObj_valid g t _ (fun x => ⟨desF_id d on x.p, rfl⟩) h
  | .animate t, g, h => onObj_valid g t _ animF_id h
  | .typeC _ _ _ _ _ _ _ _, g, h => transfer g _ rfl rfl h
  | .joinAtk _ _ _, g, h => transfer g _ rfl rfl h
  | .fromOut pl q z, g, h => by
      show Valid12 (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]
      · exact h
      · have hf : g.objs.filter (fun x => x.p.id != g.fresh) = g.objs := by
          rw [List.filter_eq_self]; intro o ho; have := h.1 o ho; simp; omega
        have := freshMove g.objs g.fresh g.fresh (newOut c pl z g.fresh) rfl h.1 h.2
        rw [hf] at this
        exact this
  | .book f hf, g, h => transfer_fresh_le g _ (congrArg (List.map _) (hf g).1) (hf g).2.1 h
  | .gen hm b hh hb, g, h => transfer_fresh_le g _ (genRun_idz hm b hh g) (genRun_frame hm b hb g).1 h
  | .lose w, g, h => transfer g _ rfl rfl h
  | .delay _ _ _ _ _, g, h => transfer g _ rfl rfl h
  | .attach a t, g, h => by
      show Valid12 (attachG g a t)
      rcases attachG_cases g a t with e | e <;> rw [e]
      · exact h
      · exact attachStamped_valid g a _ (attachF_id g t) h
  | .attachP a q, g, h => by
      show Valid12 (attachPG g a q)
      rcases attachPG_cases g a q with e | e <;> rw [e]
      · exact h
      · exact attachStamped_valid g a _ (attachPF_id g q) h
  | .putOnto t h, g, hv => by
      show Valid12 (Gm.putOnto g t h)
      rcases putOnto_cases g t h with e | e | e <;> rw [e]
      · exact hv
      · exact mvBf_valid g t (moveFirst_valid _ _ g hv)
      · have h1 := mvBf_valid g t (moveFirst_valid (fun o => o.zone != .stack && o.p.id == t) .battlefield g hv)
        rcases attachG_cases (mvBf g t) g.fresh h with e2 | e2 <;> rw [e2]
        · exact h1
        · exact attachStamped_valid _ _ _ (attachF_id _ h) h1
  | .putOntoC t, g, hv => by
      show Valid12 (Gm.putOnto g t (pickHost g t))
      rcases putOnto_cases g t (pickHost g t) with e | e | e <;> rw [e]
      · exact hv
      · exact mvBf_valid g t (moveFirst_valid _ _ g hv)
      · have h1 := mvBf_valid g t (moveFirst_valid (fun o => o.zone != .stack && o.p.id == t) .battlefield g hv)
        rcases attachG_cases (mvBf g t) g.fresh (pickHost g t) with e2 | e2 <;> rw [e2]
        · exact h1
        · exact attachStamped_valid _ _ _ (attachF_id _ (pickHost g t)) h1
  | .under e pl, g, h => by simp only [EffI.run]; split; exact h; exact onObj_valid _ g.fresh _ (fun x => ⟨gainCtl_id x.p pl, rfl⟩) (EffI.valid e g h)
  | .bind e k, g, h => EffI.valid (k g.fresh) _ (EffI.valid e g h)
  | .seq a b, g, h => EffI.valid b _ (EffI.valid a g h)
  | .choose pl k imp d n f o, g, h => EffI.valid (o (pickC g pl k imp d n f)) g h
  | .look r k, g, h => EffI.valid (k (r g)) g h
  | .lookToken r k, g, h => EffI.valid (k (r g)) g h
  | .prepareCopy source profile, g, h => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨original, inset, _, same⟩
      · simpa only [EffI.run, same] using h
      · simp only [EffI.run, same]
        have untouched : g.objs.filter (fun o => o.p.id != g.fresh) = g.objs := by
          rw [List.filter_eq_self]
          intro o member
          have := h.1 o member
          simp
          omega
        have issued := freshMove g.objs g.fresh g.fresh (PrepareOne.copyObject g original inset) rfl h.1 h.2
        rwa [untouched] at issued
  | .offerCopy player source, g, h => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨original, _, same⟩
      · simpa only [EffI.run, same] using h
      · simp only [EffI.run, same]
        have untouched : g.objs.filter (fun o => o.p.id != g.fresh) = g.objs := by
          apply List.filter_eq_self.mpr
          intro o member
          have issued := h.1 o member
          simp
          omega
        have issued := freshMove g.objs g.fresh g.fresh (castableCardCopy g player original) rfl h.1 h.2
        rwa [untouched] at issued
  | .emblem pl, g, h => by
      have hf : g.objs.filter (fun x => x.p.id != g.fresh) = g.objs := by
        rw [List.filter_eq_self]; intro o ho; have := h.1 o ho; simp; omega
      have := freshMove g.objs g.fresh g.fresh (emblemNew pl g.fresh) rfl h.1 h.2
      rw [hf] at this
      exact this
  | .destroy t rz, g, h => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact h
      · exact onObj_valid g t (destructionReplacement g) (fun _ => ⟨rfl, rfl⟩) h
      · exact transfer_fresh_le (moveBf g t z) (StickerClock.renewMoved g (moveBf g t z)) rfl
          (StickerClock.renewMoved_fresh_le _ _) (moveBf_valid g t z h)
  | .sacrifice t rz, g, h => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact h
      · exact transfer_fresh_le (moveBf g t z) (StickerClock.renewMoved g (moveBf g t z)) rfl
          (StickerClock.renewMoved_fresh_le _ _) (moveBf_valid g t z h)
  | .bottom pl q, g, h => commitReorder_valid g _ _ (botObjs_perm g pl q) h
  | .arrange pl q tp k depth, g, h => commitReorder_valid g _ _ (arrObjs_perm g pl (q g) tp (k g) depth) h

/-- any card-effect table written in the effect language -/
def effOf (tbl : (Nat × Nat) → EffI) : (Nat × Nat) → WG → WG := fun x s => { s with g := (tbl x).run s.g }

theorem effOf_valid (tbl : (Nat × Nat) → EffI) : ∀ x s, Valid12 s.g → Valid12 (effOf tbl x s).g :=
  fun x s h => (tbl x).valid s.g h

/-- MAIN (so far): with effects written in the effect language, passing priority —
including resolution and the SBA/trigger window — never produces an invalid game. -/
theorem gpass_valid_lang (t abil) (tbl : (Nat × Nat) → EffI) (p : PS) (h : Valid12 p.s.g) :
    Valid12 (gpassPrepared t abil (effOf tbl) p).s.g :=
  gpassPrepared_valid t abil _ (effOf_valid tbl) p h

/-! ## whole games: any sequence of player moves from a valid start stays valid -/

inductive Move where
  | cast (pl i : Nat)
  | act (pl src k : Nat) (cs : List Nat := [])   -- cs: creatures tapped for a crew cost (702.122a)
  | mana (pl src k : Nat) (paying : Bool)
  | pass

/-- 702.1b: a player named by a keyword parameter: a fixed seat, the controller of the keyword's
object ("your"), or the payer -/
inductive KPl where
  | seat (n : Nat) | ctrl | payer

/-- 702.1b: a keyword parameter given by a variable is an EXPRESSION over the game state, read
(evaluated) every time it is needed, never stored as a number: constants, a player's life total,
the number of battlefield permanents with a quality (Qual.hits), the keyword object's power /
toughness, sums -/
inductive KX where
  | const (n : Nat) | life (p : KPl) | count (q : Nat) | pow | tough | add (a b : KX)

def KPl.at (g : Game) (src pl : Nat) : KPl → Nat
  | .seat n => n
  | .ctrl => ((g.objs.find? fun o => o.p.id == src).map (·.p.ctrl)).getD 0
  | .payer => pl

/-- the value of a parameter expression in state g (src = the keyword's object, pl = the payer);
negative quantities read as 0 (107.1b) -/
def KX.eval (g : Game) (src pl : Nat) : KX → Nat
  | .const n => n
  | .life p => (lifeV g (p.at g src pl)).toNat   -- 810.9a (R106): the team total in a shared-team game
  | .count q => (g.objs.filter fun o => o.zone == .battlefield && Qual.hits g q o.p).length
  | .pow => ((g.objs.find? fun o => o.p.id == src).map (·.p.power)).getD 0
  | .tough => ((g.objs.find? fun o => o.p.id == src).map (·.p.tough.toNat)).getD 0
  | .add a b => a.eval g src pl + b.eval g src pl

/-- 702.21a "Ward—[cost]", 118: one part of a ward cost; a cost is a list of parts, all paid
(118.3, 601.2h all-or-nothing). Objects for discard/sacrifice are the payer's choice (Rules.wpick) -/
inductive WPart where
  | mana (k : Cost)     -- 202, 601.2f mana from the pool
  | life (n : Nat)      -- 119.4 pay N life
  | discard             -- 701.9 discard a card (any card in the payer's hand)
  | sac (q : Nat)       -- 701.21 sacrifice a permanent the payer controls with quality q (Qual.hits)
  | manaX (e : KX)      -- 702.1b "ward {X}": X generic mana, X read when paid
  | lifeX (e : KX)      -- 702.1b "ward—pay X life", X read when paid
  | manaChoice (key : Nat) (first second : Cost)  -- 118.13b: choose a half of a hybrid symbol at payment
  | unpayable

/-- 702.1b: the part as it stands NOW (variables evaluated in g); fixed parts unchanged -/
def WPart.at (g : Game) (src pl : Nat) : WPart → WPart
  | .manaX e => .mana ⟨{}, e.eval g src pl, 0, {}⟩
  | .lifeX e => .life (e.eval g src pl)
  | .manaChoice key first second =>
    match g.picks (pl, key) with
    | 0 => .mana first
    | 1 => .mana second
    | _ => .unpayable
  | p => p


theorem WPart.at_frozen (before after : Game) (src pl : Nat) (part : WPart) :
    (part.at before src pl).at after src pl = part.at before src pl := by
  cases part <;> try rfl
  case manaChoice key first second =>
    cases choice : before.picks (pl, key) with
    | zero => simp [WPart.at, choice]
    | succ n => cases n <;> simp [WPart.at, choice]

/-- item 0 (12-09): a GENERIC special action (116.2) supplied by the rules record: when player pl may take
it (ok: turn position, game, player; the loop adds "pl holds priority") and what it does: each object
changed in place by h (Kept: id, zone, token, owner, controller stay) and new extension-store records e
(Game.ext). The loop can also charge a fee and move a selected outside card into the acting owner's
hand, or discard a selected card. A leaf module supplies the action's card data and condition. -/
structure SAct where
  ok : TurnPos → Game → Nat → Bool := fun _ _ _ => false
  h : Nat → Game → GO → GO := fun _ _ o => o
  e : Nat → Game → Nat → List (List Int) := fun _ g => g.ext
  ev : Nat → Game → List Event := fun _ _ => []   -- W4 (116.2i, 901.9, 701.51, 505.5): events the action logs (a die roll, chaos ensues, ...); the loop collects what they trigger (fcRound)
  nr : Nat → Game → Nat := fun _ _ => 0   -- W4 (706.2): how many die rolls / coin flips it makes (advances Game.nRand, the index into dieO)
  dn : Nat → Game → List (Nat × (Int × Int) × Nat) := fun _ g => g.down   -- W4 (708.2a, 311.6, 901.4): the face-down record after the action (a command-zone card turned face up / down)
  se : Bool := false   -- W4 (901.9, 116.2i): the action may be taken only while the stack is empty (the loop checks WG.stack, which the game record does not show)
  hh : ∀ pl g, Kept (h pl g) := by intro _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  fee : TurnPos → Game → Nat → Option Cost := fun _ _ _ => none
  lifeFee : TurnPos → Game → Nat → Nat := fun _ _ _ => 0
  turnEvent : TurnPos → Nat → Option Event := fun _ _ => none
  takeOutside : Nat → Game → Option Nat := fun _ _ => none -- card id to bring into the acting owner’s hand
  discardCard : Nat → Game → Option Nat := fun _ _ => none -- card id to discard from the acting player’s hand
  stamps : Nat → Game → Nat := fun _ _ => 0 -- timestamp values consumed by the action
  delayed : Nat → Game → Game → List DT := fun _ _ _ => [] -- delayed abilities from taking the action

/-- the game after special action a taken by pl -/
def SAct.run (a : SAct) (pl : Nat) (g : Game) : Game :=
  { g with objs := g.objs.map (a.h pl g), ext := a.e pl g, evs := g.evs ++ a.ev pl g, nRand := g.nRand + a.nr pl g, down := a.dn pl g,
           fresh := g.fresh + a.stamps pl g }

/-- item 3 (R32): a GENERIC cast cost part (601.2g-h) supplied by the rules record: an in-place change
of objects (Kept) made when a cast goes through, e.g. tapping the creatures chosen for convoke /
artifacts for improvise (the choice is an input of the game, read from Game.ext for the spell about to
get id g.fresh; a matching cost reduction goes through Rules.cred). Proved once for all of them. -/
structure XCast where
  h : Game → Nat → GO → GO := fun _ _ o => o
  hh : ∀ g nm, Kept (h g nm) := by intro _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

structure Rules where
  table : CR.Table
  abil : GO → List GPat
  eff : (Nat × Nat) → EffI
  cost : Nat → Cost
  sorc : Nat → Bool
  ab : Nat → List Ab
  mab : Nat → List MAb
  main : Bool
  opponentChoosesMode : Nat → Bool := fun _ => false
  opponentChoosesTargets : Nat → Bool := fun _ => false
  isLand : Nat → Bool := fun _ => false   -- 305: which card names are lands (card data)
  mayUp : Game → Nat → Bool := fun _ _ => false   -- 116.2b/702.37e/702.168d/701.40b (R21): face-down permanent i may be turned face up now by its own procedure (it has a morph/disguise cost it would have face up, or is a manifested/cloaked creature card) and the cost is paid (card data + payment choice)
  upMega : Game → Nat → Bool := fun _ _ => false  -- 702.37b: the selected procedure pays the megamorph cost
  upChoice : Game → Nat → Option Nat := fun _ _ => none  -- 702.37f/702.168e: X chosen for this turn-face-up procedure
  upCost : Game → Nat → Cost := fun _ _ => ⟨{}, 0, 0, {}⟩   -- 702.37e/702.168d (R23, GAPS 315c): the cost of face-down permanent i's turn-face-up procedure (morph/disguise cost; {0} for manifest/cloak of a creature card, 701.40b); the loop pays it from the pool
  extraLands : Nat → Nat := fun _ => 0     -- 305.2: extra land drops a permanent with this name grants its controller
  extraP : Nat → Nat := fun _ => 0          -- 305.2: extra land drops this turn from resolved effects, per player
  wpay : (Nat × Nat) → Bool := fun _ => false   -- 702.21a: does the targeting spell's controller pay this ward trigger's cost (choice)
  wcost : Nat → List WPart := fun k => [.mana ⟨{}, k, 0, {}⟩]   -- 702.21a: the cost a ward instance's parameter names (card data; default "ward {k}")
  wpick : (Nat × Nat) → List Nat := fun _ => []    -- 702.21a: the objects the payer chooses, one per discard/sacrifice part in order (choice)
  maxHand : Game → Nat → Option Nat := fun _ _ => some 7   -- 402.2: maximum hand size per player (none = no maximum); effects may change it
  modalSpell : Nat → Bool := fun _ => false  -- 700.17: distinguishes printed modal choices from cost variants
  modes : Nat → Nat := fun _ => 1          -- 700.2: number of modes of a card (1 = not modal)
  xs : Nat → Nat := fun _ => 0             -- 107.3: number of {X} in the card's mana cost
  ntg : Nat → Nat → Nat := fun _ _ => 0    -- 601.2c: targets the spell needs, per mode
  atinst : Nat → Nat → List Nat := fun _ _ => []   -- 115.3 (R20): the same groups for activated ability k of card nm (602.2b)
  trinst : Nat × Nat → List Nat := fun _ => []   -- 115.3/603.3d (R22): the "target" groups of triggered ability key (source, ability); checked when the trigger is announced (GameValidAll.tchPrune)
  tinst : Nat → Nat → List Nat := fun _ _ => []   -- 115.3 (R19): sizes of the consecutive groups of the target list, one per instance of the word "target" (per mode); targets past the listed groups are ungrouped
  effMX : (Nat × Nat) → Nat → Nat → List Nat → EffI := fun k _ _ _ => eff k   -- 601.2b: the spell's effect for the chosen mode, X and additional costs paid ("if it was kicked")
  effCtx : Nat → Nat → (Nat × Nat) → EffI → EffI := fun _ _ _ e => e   -- 101.4: the resolving effect built with the loop context (active player, seat count); default unchanged
  effDv : (Nat × Nat) → Nat → Nat → List Nat → List Nat → EffI := fun k m x a _ => effMX k m x a   -- 601.2d: the effect given the announced division (one part per target, in target order)
  hybridSymbols : Nat → Option Nat → List (Cost × Cost) := fun _ _ => []
    -- 107.4e/118.13a: each symbol's two halves in the base or selected alternative cost
  alts : Nat → List Cost := fun _ => []     -- 118.9/601.2b: alternative costs the card offers (at most one may be chosen)
  altOK : Game → Nat → Nat → Nat → Bool := fun _ _ _ _ => true   -- 601.2b (R30, GAPS 336): may player pl choose alternative cost j of card nm in game g now (card-data condition such as spectacle's, 702.137a)
  manaAllowed : Game → GO → Nat → Bool := fun _ _ _ => true
    -- 602.5: restrictions on a mana ability, indexed in the separate mana-ability table
  manaReplacement : Game → GO → MAb → Mana := fun _ _ a => a.out
  mtrig : Game → GO → MAb → Mana := fun _ _ _ => {}   -- 605.1b/605.4a (R30, GAPS 325): the mana added by triggered mana abilities in force that trigger on activating mana ability a of o (they resolve at once, no stack)
  adds : Nat → List Cost := fun _ => []     -- 118.8/601.2b: optional additional costs (kicker etc.), each at most once
  repeatAdd : Nat → Nat → Bool := fun _ _ => false -- 702.56a: additional cost indices that may be paid repeatedly
  divs : Nat → Nat → Nat := fun _ _ => 0   -- 601.2d: amount card nm in mode md divides among its targets (0 = no division)
  extra : TurnPos → Option TurnPos := fun _ => none   -- 500.10: an effect adds a step right after this one (the new step's position)
  skips : TurnPos → Bool := fun _ => false   -- 500.11/614.10: steps skipped by effects ("skip your untap step")
  mv : Nat → Nat := fun _ => 0   -- 202.3: a card's mana value by name (card data)
  extras : TurnPos → List TurnPos := fun _ => []   -- 500.9/500.10 (R26, GAPS 316): steps/phases effects added right after this one, in order of creation (the most recent is taken first)
  tmore : Game → List (Waiting (Nat × Nat) → Nat) := fun _ => []   -- 603.2d (R26, GAPS 332): static "triggers an additional time" effects in force (card data read from the game); additive
  tonce : (Nat × Nat) → Bool := fun _ => false   -- 603.2h (R26): triggered ability key worded "this ability triggers only once each turn"
  tif : (Nat × Nat) → Game → Bool := fun _ _ => true   -- 603.4 (R36, GAPS 348): intervening-if condition of triggered ability key (card data), read on the game right after the event; the loop reads it from WG.wif, which a game starts with (CR/WinDataFixed.lrun_rules)
  smv : Game → Nat → Nat := fun g h => ((g.objs.find? (·.p.id == h)).map (fun o => mv o.p.name)).getD 0   -- 702.85c/701.57a: the mana value object h would have as the spell cast now (X = 0, chosen half: card data); default its card's
  fdProf : Nat → Option ((Int × Int) × Nat) := fun _ => none   -- 708.4/702.37c/702.168c (R27, GAPS 315): the face-down profile a card may be cast with (morph/megamorph: 2/2 no abilities; disguise: + ward bit), none = it can't be cast face down (card data)
  fdKps : Nat → List (Nat × Nat) := fun _ => []   -- 702.168a (R27): keyword parameters of that profile (disguise: (ward, 2)), Game.dkwp
  sa : Nat → SAct := fun _ => {}   -- item 0 (12-09): generic special actions (FIn.sa pl k takes the k-th), each given by a leaf module
  tba : SAct := {}   -- W4 (505.3, 505.5, 703.4e, 718.4, 904.9): the variant's game-level turn-based action as a step begins (ok: the step entered, the game, the active player): taken by the loop on entering the step (GameValidAllP1.entW0, after the lore counters), its events collected like the step-begin events; default none
  xcast : XCast := {}   -- item 3 (R32): generic cast cost part (XCast), applied by the loop when a cast goes through (GameValidAllP4.fdIn)
  xsac : Game → Nat → List Nat := fun _ _ => []   -- R33 core pass (b): permanents the caster sacrifices as a cast cost part (601.2h; emerge 702.119a, casualty 702.153a, bargain 702.166a, "as an additional cost, sacrifice ..."), for the spell that gets id g.fresh in game g (the choice is an input of the game, read from Game.ext by card data); sacrificed (701.21a) as the cast goes through, only those the caster controls
  xexi : Game → Nat → List Nat := fun _ _ => []   -- R33 core pass (b): cards the caster exiles from their graveyard as a cast cost part (601.2h; delve 702.66a, escape-style "exile N other cards"), for the spell that gets id g.fresh; only cards they own in a graveyard
  xret : Game → Nat → List Nat := fun _ _ => []   -- R33 core pass (b): permanents the caster returns to their owners' hands as a cast cost part (601.2h; web-slinging 702.188a, sneak 702.190a), for the spell that gets id g.fresh; only those the caster controls
  cred : Game → Nat → Nat → Nat := fun _ _ _ => 0   -- 601.2f/702.41a (R27): generic cost reduction in force when player pl casts card nm now (affinity: the count of what pl controls; card data read from the game)
  credC : Game → Nat → Nat → Cost := fun _ _ _ => { colored := {}, generic := 0 }   -- R83 (GAPS 361): 601.2f coloured reductions (702.51a convoke paying a creature's colour, ruling 13479) applied by 118.7 (Cost.redBy) before the generic cred; default none (credC_default)
  credA : Game → Nat → Nat → Option Nat → Nat := fun _ _ _ _ => 0   -- R37 (GAPS 346 (c)): 601.2f reductions that depend on the alternative cost chosen (card data; 702.180a harmonize: the tapped creature's power), added to cred by castC (GameValidAllP4.credAF)
  mayhem : Nat → Option (Option Nat) := fun _ => none   -- 702.187: some none uses the normal cost, some (some j) uses alternative cost j
  gyc : Nat → Option (Option Nat × Bool) := fun _ => none   -- 601.3 (R35, GAPS 344): card nm's own static permission to be cast from its owner's graveyard (flashback 702.34a, escape 702.138a, harmonize 702.180a, jump-start 702.133a, retrace 702.81a): (alternative cost index it must be cast for, none = its mana cost; exiled instead whenever it would leave the stack)
  aftermath : Nat → Bool := fun _ => false   -- 702.127: whether the selected spell half has aftermath
  beam : Nat → Option Nat := fun _ => none   -- 702.196a: the spell name's Beam me up alternative-cost slot
  canBeam : Game → GO → Bool := fun _ _ => true   -- 702.196b: whether a creature may be returned to pay Beam me up
  disturb : Nat → Option Nat := fun _ => none   -- 702.146a: front-face name to the configured alternative-cost slot on the back face
  assist : Nat → Bool := fun _ => false   -- 702.132a (R35, GAPS 340): card nm has assist (another player chosen by the caster may pay generic mana of its total cost)
  castExt : Nat → Option Nat → Nat → List (Nat × List Int) := fun _ _ _ => []   -- R36 (GAPS 346 (b)): card nm cast for alternative cost alt (none = its mana cost) as spell id sp: extension-store rows (tag, row) the cast writes as it goes through (disturb 702.146b marks the spell for EnterTF, 712.11a). Reason for a new field: castMark had no card-data hook keyed by the cost paid; the rows only touch Game.ext, which no invariant reads
  exSA : Nat → List (Cost × Cost × Bool) := fun _ => []   -- 116.2/702.170a/702.143a (R31, GAPS 340 (4)): special actions exiling this card from its owner's hand: (cost paid now, cost to cast it later, sorcery timing for that cast?)
  -- W2 (cast pipeline, one hub pass). Every default keeps the old behaviour.
  tyTime : Bool := false   -- W2 (301.1/302.1/303.1/304.1/306.1, 300.2, 300.2b/308.1): the cast input derives a card's timing from its card types: sorcery timing unless it is an instant (a kindred instant included) or has flash (flashO); false = the free card data Rules.sorc as before
  flashO : GO → Bool := fun _ => false   -- W2 (702.8a): the object has flash (read with tyTime)
  flashWhen : Game → Nat → GO → Bool → Option Nat → List Nat → Bool := fun _ _ _ _ _ _ => false
    -- 601.3b/d: game, caster, selected card face, face-down choice, alternative cost, additional costs
  flashIf : Nat → Option Nat → List Nat → Bool := fun _ _ _ => false   -- W2 (601.3c, 702.48a offering): card nm may be cast as though it had flash when this alternative cost / these additional costs are chosen (card data)
  mOK : Nat → Nat → Option Nat → List Nat → Bool := fun _ _ _ _ => true   -- W2 (700.2h, 700.2c, 702.33g, 702.42a, 702.120a, 702.96b, 702.113b, 702.166d, 702.174m, 702.194c): mode md of card nm may be chosen with alternative cost alt and additional costs adds (a mode with its own cost; the kicked / bargained / gift / teamwork / awaken / overload variant of the text with its own targets, ...): ONE coupling gate between the mode (with its target count Rules.ntg) and the cost choices; card data
  plotElsewhere : Game → Nat → GO → Bool := fun _ _ _ => false
  exSAk : Nat → Nat → Nat := fun _ _ => 0   -- W2 (116.2f/h/k): timing kind of special action k of card nm (Rules.exSA): 0 = as R31 (own turn; with the flag also main phase and empty stack), 1 = plot (own turn, empty stack: 116.2k), 2 = suspend (any time pl could begin to cast the card: 116.2f; W2c: no later cast permission, 702.62a), 3 = foretell (own turn; W2c: exiled face down, its owner may look at it: 116.2h, 702.143a)
  suspendProhibited : Game → Nat → GO → Bool := fun _ _ _ => false -- 702.62c: a casting prohibition blocks the suspend special action
  castWhen : Nat → TurnPos → Game → Bool := fun _ _ _ => true   -- W2b (506.8a-f): card nm may be cast now (turn position, game: the combat-relative windows "only before/after attackers/blockers are declared", "only during combat", the first combat of the turn, skipped steps); read by the cast input's gate (castGate)
  actWhen : GO → Nat → TurnPos → Game → Bool := fun _ _ _ _ => true   -- W2b (506.8g, 702.142a boast, 602.5): activated ability k of permanent o may be activated now (same windows for abilities; conditions such as "only if this creature attacked this turn"); read by the loop's activation check (actBlocked)
  noMC : Nat → Bool := fun _ => false   -- W2c (118.6, 118.6a, 202.1b): card nm has no mana cost (an unpayable cost): cast only for an alternative cost, without paying its mana cost, under a permission naming a cost, or face down; read by castGate
  minTg : Nat → Nat → Option Nat := fun _ _ => none -- if specified, ntg is the maximum instead of an exact count
  actTargetRange : Nat → Nat → Option (Nat × Nat) := fun _ _ => none -- permitted target counts for an activation

/-- 305.9 (R20): the object pl would cast by `.cast pl i` is a land card (by its card name; a modal
DFC with a land back face is cast by its front face name), which can never be cast as a spell -/
def landCast (R : Rules) (c : CS) (pl i : Nat) : Bool :=
  (findCast c.ps.s.g pl i).any (fun o => R.isLand o.p.name)

/-- 205.4e (R21): the object pl would cast is a legendary instant or sorcery and pl controls no
legendary creature or legendary planeswalker on the battlefield (a phased-out one is treated as though it does not exist, 702.26b) -/
def legCastBad (c : CS) (pl i : Nat) : Bool :=
  (findCast c.ps.s.g pl i).any (fun o => o.p.legend && o.p.nonperm) &&
    !(c.ps.s.g.objs.any fun x => onBf x && !(c.ps.s.g.out.any (·.1 == x.p.id)) && x.p.ctrl == pl && x.p.isLegendary && (x.p.isCreature || x.p.pw))

/-- 106.12b: the configured replacement outcome applies to mana
production when the ability pays a tap cost. -/
def replaceManaProduction (R : Rules) (g : Game) (o : GO) (a : MAb) : MAb :=
  if a.tapC then { a with out := R.manaReplacement g o a } else a

/-- 605.4a: the replaced mana plus any triggered mana abilities it sets off;
mana abilities it triggers (605.1b), which resolve immediately after it -/
def mTrig (R : Rules) (g : Game) (o : GO) (a : MAb) : MAb :=
  let replaced := replaceManaProduction R g o a
  { a with out := replaced.out.add (R.mtrig g o replaced) }

/-- R33 (b): exile card i from pl's graveyard (one zone change, 400.7) -/
def exQ (pl i : Nat) : GO → Bool := fun o => o.zone != .stack && (o.p.id == i && o.zone == .graveyard && o.owner == pl)

def exGy (pl : Nat) (g : Game) (l : List Nat) : Game := l.foldl (fun g i => moveFirst (exQ pl i) .exile g) g

theorem exGy_valid (pl : Nat) : ∀ (l : List Nat) (g : Game), Valid12 g → Valid12 (exGy pl g l)
  | [], _, h => h
  | i :: l, g, h => exGy_valid pl l _ (moveFirst_valid _ _ _ h)

theorem exGy_outside (pl : Nat) : ∀ (l : List Nat) (g : Game), (exGy pl g l).outside = g.outside
  | [], _ => rfl
  | i :: l, g => (exGy_outside pl l _).trans (by show (moveFirst (exQ pl i) .exile g).outside = g.outside; unfold moveFirst; split <;> rfl)
theorem exGy_fcast (pl : Nat) : ∀ (l : List Nat) (g : Game), (exGy pl g l).fcast = g.fcast
  | [], _ => rfl
  | i :: l, g => (exGy_fcast pl l _).trans (by show (moveFirst (exQ pl i) .exile g).fcast = g.fcast; unfold moveFirst; split <;> rfl)
theorem exGy_ctleffs (pl : Nat) : ∀ (l : List Nat) (g : Game), (exGy pl g l).ctleffs = g.ctleffs
  | [], _ => rfl
  | i :: l, g => (exGy_ctleffs pl l _).trans (by show (moveFirst (exQ pl i) .exile g).ctleffs = g.ctleffs; unfold moveFirst; split <;> rfl)
theorem exGy_evs (pl : Nat) : ∀ (l : List Nat) (g : Game), g.evs.length ≤ (exGy pl g l).evs.length
  | [], _ => Nat.le_refl _
  | i :: l, g => Nat.le_trans (by show g.evs.length ≤ (moveFirst (exQ pl i) .exile g).evs.length; unfold moveFirst; split <;> simp) (exGy_evs pl l _)

/-- R33 (b): after a cast that went through (a new object), the caster sacrifices the permanents of the cast cost part -/
def xsList (R : Rules) (pl : Nat) (c c' : CS) : List Nat :=
  (R.xsac c.ps.s.g c.ps.s.g.fresh).filter (fun i => (findBf c'.ps.s.g i).any (·.p.ctrl == pl))

def xrList (R : Rules) (pl : Nat) (c c' : CS) : List Nat :=
  (R.xret c.ps.s.g c.ps.s.g.fresh).filter (fun i => (findBf c'.ps.s.g i).any (·.p.ctrl == pl))

/-- Record the new exile identities from the cost payment itself,
starting after the earlier sacrifice and return costs have finished. -/
def exileCastCosts (player spell : Nat) (before : Game) (cards : List Nat) : Game :=
  let after := exGy player before cards
  let exiled := (after.evs.drop before.evs.length).filterMap fun
    | .zone _ id .graveyard .exile => some id
    | _ => none
  { after with links := exiled.foldl (fun links id => CR.Linked.record links spell .castExile id) after.links }

@[simp] theorem exileCastCosts_nil (player spell : Nat) (g : Game) :
    exileCastCosts player spell g [] = g := by
  simp [exileCastCosts, exGy]

theorem exileCastCosts_outside (player spell : Nat) (g : Game) (cards : List Nat) :
    (exileCastCosts player spell g cards).outside = g.outside :=
  exGy_outside player cards g

theorem exileCastCosts_ctleffs (player spell : Nat) (g : Game) (cards : List Nat) :
    (exileCastCosts player spell g cards).ctleffs = g.ctleffs :=
  exGy_ctleffs player cards g

theorem exileCastCosts_fcast (player spell : Nat) (g : Game) (cards : List Nat) :
    (exileCastCosts player spell g cards).fcast = g.fcast :=
  exGy_fcast player cards g

def xsCast (R : Rules) (pl : Nat) (c c' : CS) : CS :=
  if c'.ps.s.g.fresh = c.ps.s.g.fresh then c'
  else { c' with ps := { c'.ps with s := { c'.ps.s with g := exileCastCosts pl c.ps.s.g.fresh (retAll (sacAll c'.ps.s.g (xsList R pl c c')) (xrList R pl c c')) (R.xexi c.ps.s.g c.ps.s.g.fresh) } } }

/-- every property of the cast result kept by the caster's sacrifices holds after the cost part -/
theorem xsCast_cases (P : CS → Prop) (R : Rules) (pl : Nat) (c c' : CS) (h0 : P c')
    (h1 : ∀ l r e, P { c' with ps := { c'.ps with s := { c'.ps.s with g := exileCastCosts pl c.ps.s.g.fresh (retAll (sacAll c'.ps.s.g l) r) e } } }) : P (xsCast R pl c c') := by
  unfold xsCast; split
  · exact h0
  · exact h1 _ _ _

def Move.apply (R : Rules) : Move → CS → CS
  | .cast pl i, c => if decide (R.table.n ≤ pl) || landCast R c pl i || legCastBad c pl i then c else xsCast R pl c (Gm.cast R.cost R.sorc R.main c pl i)   -- 305.9, 205.4e; R33 (b) sacrifice cost part
  | .act pl src k cs, c => activate (fun o => abNow R.ab c.ps.s.g o.p) R.main c pl src k cs
  | .mana pl src k paying, c =>
    let g := c.ps.s.g
    activateMana (fun o =>
      if R.manaAllowed g o k then (abNow R.mab g o.p).map (mTrig R g o) else [])
      paying c pl src k
  | .pass, c => { c with ps := gpassPrepared R.table R.abil (effOf R.eff) c.ps }

theorem Move.apply_cast (R : Rules) (c : CS) (pl i : Nat) :
    (Move.cast pl i).apply R c = if decide (R.table.n ≤ pl) || landCast R c pl i || legCastBad c pl i then c else xsCast R pl c (Gm.cast R.cost R.sorc R.main c pl i) := rfl

/-- any property the unchanged state and the core cast both have holds after a `.cast` move -/
theorem Move.cast_cases (P : CS → Prop) (R : Rules) (c : CS) (pl i : Nat) (h0 : P c)
    (h1 : P (xsCast R pl c (Gm.cast R.cost R.sorc R.main c pl i))) : P ((Move.cast pl i).apply R c) := by
  rw [Move.apply_cast]; split <;> assumption

def play (R : Rules) (ms : List Move) (c : CS) : CS := ms.foldl (fun c m => m.apply R c) c

theorem move_valid (R : Rules) (m : Move) (c : CS) (h : Valid12 c.ps.s.g) : Valid12 (m.apply R c).ps.s.g := by
  cases m with
  | cast pl i => exact Move.cast_cases (fun c => Valid12 c.ps.s.g) R c pl i h (xsCast_cases (fun c => Valid12 c.ps.s.g) R pl c _ (cast_valid _ _ _ c pl i h) (fun l r e => exGy_valid pl e _ (retAll_valid r _ (sacAll_valid l _ (cast_valid _ _ _ c pl i h)))))
  | act pl src k cs => exact activate_valid _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_valid _ _ c pl src k h
  | pass => exact gpass_valid_lang _ _ _ _ h

/-- THEOREM: no sequence of legal-or-illegal player inputs ever reaches a game state with a
duplicated or out-of-range object id, for any card pool written in the effect language. -/
theorem play_valid (R : Rules) : ∀ (ms : List Move) (c : CS), Valid12 c.ps.s.g → Valid12 (play R ms c).ps.s.g
  | [], c, h => h
  | m :: ms, c, h => play_valid R ms (m.apply R c) (move_valid R m c h)

/-- a fresh game: objects numbered 0..n-1, counter n -/
theorem start_valid (g : Game) (h : g.objs.map (·.p.id) = List.range g.objs.length) (hf : g.fresh = g.objs.length) :
    Valid12 g := by
  constructor
  · intro o ho
    have : o.p.id ∈ List.range g.objs.length := h ▸ List.mem_map_of_mem ho
    rw [hf]; simpa using this
  · unfold Valid₂; rw [h]; exact List.nodup_range

end CR.GameValid

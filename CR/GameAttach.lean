import CR.GameTap
import CR.GameCards
import CR.GameCombatStep
import CR.StickerClock
/-!
# 701.3 attach in the loop: 303.4d/j, 301.5c, 701.3b-c

`attachG g a t` = "attach permanent a to permanent t" (an instruction of the effect language,
`EffI.attach`, and the last step of an Aura spell resolving, GameValidStack.auraRes).
* 303.4d an Aura can't enchant itself; 301.5c an Equipment can't equip itself (same check)
* 301.5c an Equipment that's also a creature can't equip (reconfigure aside: GAPS)
* 702.16c nothing attaches to a permanent with protection from it (live kwP6, Game.protFrom)
* 303.4j/701.3b an attempt to attach where it can't legally go does nothing;
  attaching to what it is already attached to does nothing
* 701.3c a real attach gives a new timestamp (the game counter value, 613.7e)
-/
namespace CR.Gm
open CR

/-- 301.5/301.6 (W0c): subtype ids of Equipment and Fortification (Perm.subs) -/
def subEquipment : Nat := 9001
def subFortification : Nat := 9002

/-- 303.4d / 301.5c: may permanent `a` become attached to permanent `h` -/
def attachLegal (a h : GO) : Bool :=
  a.p.id != h.p.id &&
    (if a.p.aura then !a.p.creatureOrBattle && a.p.enchK != 4 && SB.hostA a.p h.p     -- 303.4a enchant restriction
     else (a.p.subs.contains subEquipment || a.p.subs.contains subFortification) &&
       (!a.p.creatureOrBattle || a.p.reconf) &&                 -- 301.5c, reconfigure exception
       (!a.p.subs.contains subEquipment || h.p.isCreature) &&        -- 301.5 (W0c): an Equipment only to a creature
       (!a.p.subs.contains subFortification || h.p.ctype.testBit SB.CT.land))   -- 301.6 (W0c): a Fortification only to a land

def attachF (g : Game) (t : Nat) (x : GO) : GO :=
  -- 702.151b: an attached reconfigure permanent is not a creature
  { x with p := { x.p with attached := some t, ts := g.fresh, creatureOrBattle := x.p.creatureOrBattle && !x.p.reconf } }

/-- Applying a new attachment consumes the timestamp written by the attachment edit. -/
def attachStamped (g : Game) (a : Nat) (f : GO → GO) : Game :=
  { StickerClock.renew { g with fresh := g.fresh + 1 } a with objs := (onObj g a f).objs }

theorem attachStamped_fresh (g : Game) (a : Nat) (f : GO → GO) :
    g.fresh + 1 ≤ (attachStamped g a f).fresh := by
  simp [attachStamped, StickerClock.renew]

def attachG (g : Game) (a t : Nat) : Game :=
  match findBf g a, findBf g t with
  | some o, some h =>
    if attachLegal o h && !protFrom g h o.p && o.p.attached != some t &&
        attachmentHostInRange g o.p h.p then
      attachStamped g a (attachF g t)
    else g
  | _, _ => g

theorem attachG_cases (g : Game) (a t : Nat) : attachG g a t = g ∨ attachG g a t = attachStamped g a (attachF g t) := by
  unfold attachG; split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem attachF_id (g : Game) (t : Nat) (x : GO) : (attachF g t x).p.id = x.p.id ∧ (attachF g t x).zone = x.zone := ⟨rfl, rfl⟩

/-- 303.4j / 701.3b: an attach that isn't legal does nothing -/
theorem attach_illegal (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (hl : attachLegal o h = false) : attachG g a t = g := by
  simp [attachG, ho, hh, hl]

/-- 701.3b: only an Aura, Equipment, or Fortification can be attached. -/
theorem attach_wrong_type (g : Game) (a t : Nat) (o h : GO)
    (found : findBf g a = some o) (target : findBf g t = some h)
    (aura : o.p.aura = false) (equipment : o.p.subs.contains subEquipment = false)
    (fortification : o.p.subs.contains subFortification = false) : attachG g a t = g :=
  attach_illegal g a t o h found target (by
    simp only [attachLegal, aura, equipment, fortification, Bool.false_eq_true, ite_false,
      Bool.false_or, Bool.false_and, Bool.and_false])

theorem attach_out_of_range (g : Game) (a t : Nat) (o h : GO)
    (found : findBf g a = some o) (target : findBf g t = some h)
    (outside : attachmentHostInRange g o.p h.p = false) : attachG g a t = g := by
  simp [attachG, found, target, outside]

theorem attachG_fresh_of_legal (g : Game) (a t : Nat) (o h : GO)
    (ho : findBf g a = some o) (hh : findBf g t = some h)
    (legal : attachLegal o h && !protFrom g h o.p && o.p.attached != some t)
    (reachable : attachmentHostInRange g o.p h.p = true) :
    (g.fresh + 1) ≤ (attachG g a t).fresh := by
  simpa [attachG, ho, hh, legal, reachable] using attachStamped_fresh g a (attachF g t)

theorem attachG_same (g : Game) (a t : Nat) (o : GO)
    (found : findBf g a = some o) (same : o.p.attached = some t) :
    attachG g a t = g := by
  unfold attachG
  rw [found]
  split <;> simp_all

/-- 303.4d: an Aura (or anything) can't be attached to itself: attaching a to a does nothing -/
theorem attach_self (g : Game) (a : Nat) : attachG g a a = g := by
  unfold attachG; split
  · rename_i o h ho hh
    have e1 := (List.find?_some ho); have e2 := (List.find?_some hh)
    simp only [Bool.and_eq_true, beq_iff_eq] at e1 e2
    have : attachLegal o h = false := by simp [attachLegal, e1.1, e2.1]
    simp [this]
  · rfl

/-- 301.5c: an Equipment that's also a creature (not an Aura) can't become attached -/
theorem attach_creature (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (ha : o.p.aura = false) (hc : o.p.creatureOrBattle = true) (hr : o.p.reconf = false) : attachG g a t = g :=
  attach_illegal g a t o h ho hh (by simp [attachLegal, ha, hc, hr])

/-- 701.3a: a legal attach puts a onto t (the object a, on the battlefield, now names t) -/
theorem attach_does (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (hl : attachLegal o h = true) (hp : protFrom g h o.p = false) (hn : o.p.attached ≠ some t)
    (reachable : attachmentHostInRange g o.p h.p = true) :
    ∃ x ∈ (attachG g a t).objs, x.p.id = a ∧ x.zone = .battlefield ∧ x.p.attached = some t := by
  have hm := List.mem_of_find?_eq_some ho
  have e1 := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at e1
  have hz : o.zone = .battlefield := by simpa [onBf] using e1.2
  have hn' : (o.p.attached != some t) = true := by simpa using hn
  simp only [attachG, ho, hh, hl, hp, hn', reachable, Bool.not_false, Bool.and_self, ite_true, attachStamped, onObj, List.mem_map]
  exact ⟨attachF g t o, ⟨o, hm, by simp [e1.1, hz]⟩, e1.1, hz, rfl⟩

end CR.Gm

namespace CR.Gm
open CR

/-! ## 303.4 Auras enchanting players (enchant player, kind 4) -/

def attachPF (g : Game) (q : Nat) (x : GO) : GO :=
  { x with p := { x.p with attachedPl := some q, attached := none, ts := g.fresh } }

/-- An enchant-player Aura can attach to a player still in the game without protection from it. -/
def attachPlayerLegal (g : Game) (o : GO) (q : Nat) : Bool :=
  o.p.aura && !o.p.creatureOrBattle && o.p.enchK == 4 && (g.pls[q]?).any (fun pl => !pl.lost) && !protPl g q o.p &&
    combatSeatInRange g o.p.ctrl q

/-- Attach Aura a to player q if they are an eligible new target. -/
def attachPG (g : Game) (a q : Nat) : Game :=
  match findBf g a with
  | some o => if attachPlayerLegal g o q && o.p.attachedPl != some q then attachStamped g a (attachPF g q) else g
  | none => g

theorem creatureAura_cannot_attach_player (g : Game) (a q : Nat) (o : GO)
    (found : findBf g a = some o) (creatureOrBattle : o.p.creatureOrBattle = true) :
    attachPG g a q = g := by
  simp [attachPG, found, attachPlayerLegal, creatureOrBattle]

theorem attach_player_out_of_range (g : Game) (a player : Nat) (aura : GO)
    (found : findBf g a = some aura) (outside : combatSeatInRange g aura.p.ctrl player = false) :
    attachPG g a player = g := by
  simp [attachPG, attachPlayerLegal, found, outside]

theorem attachPF_id (g : Game) (q : Nat) (x : GO) : (attachPF g q x).p.id = x.p.id ∧ (attachPF g q x).zone = x.zone := ⟨rfl, rfl⟩

theorem attachPG_cases (g : Game) (a q : Nat) : attachPG g a q = g ∨ attachPG g a q = attachStamped g a (attachPF g q) := by
  unfold attachPG; split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem attachPG_same (g : Game) (a q : Nat) (o : GO)
    (found : findBf g a = some o) (same : o.p.attachedPl = some q) :
    attachPG g a q = g := by
  simp [attachPG, found, same]

theorem attachPG_fresh_of_legal (g : Game) (a q : Nat) (o : GO)
    (found : findBf g a = some o) (eligible : attachPlayerLegal g o q = true)
    (newTarget : o.p.attachedPl ≠ some q) :
    (g.fresh + 1) ≤ (attachPG g a q).fresh := by
  simpa [attachPG, found, eligible, newTarget] using attachStamped_fresh g a (attachPF g q)

theorem attachPG_protected (g : Game) (a q : Nat) (o : GO)
    (found : findBf g a = some o) (protection : protPl g q o.p = true) :
    attachPG g a q = g := by
  simp [attachPG, found, attachPlayerLegal, protection]

/-- attach to a target: a permanent (attachG) or a player (attachPG) -/
def attachT (g : Game) (a : Nat) : Tgt → Game
  | .obj h => attachG g a h
  | .pl q => attachPG g a q

/-- what every attach does to the object: only attachment fields, timestamp, creature status -/
def AttF (f : GO → GO) : Prop :=
  ∀ x, (f x).p.id = x.p.id ∧ (f x).zone = x.zone ∧ (f x).token = x.token ∧ (f x).owner = x.owner ∧ (f x).p.ctrl = x.p.ctrl

theorem attachT_cases (g : Game) (a : Nat) (t : Tgt) : attachT g a t = g ∨ ∃ f, AttF f ∧ attachT g a t = attachStamped g a f := by
  cases t with
  | obj h =>
    rcases attachG_cases g a h with e | e
    · exact Or.inl e
    · exact Or.inr ⟨attachF g h, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, e⟩
  | pl q =>
    rcases attachPG_cases g a q with e | e
    · exact Or.inl e
    · exact Or.inr ⟨attachPF g q, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, e⟩

/-- 303.4a: an Aura with enchant player becomes attached to the player -/
theorem attachPG_does (g : Game) (a q : Nat) (o : GO) (ho : findBf g a = some o) (eligible : attachPlayerLegal g o q = true) :
    ∃ x ∈ (attachPG g a q).objs, x.p.id = a ∧ x.zone = .battlefield ∧ x.p.attachedPl = some q := by
  have hm := List.mem_of_find?_eq_some ho
  have e1 := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at e1
  have hz : o.zone = .battlefield := by simpa [onBf] using e1.2
  by_cases same : o.p.attachedPl = some q
  · rw [attachPG_same g a q o ho same]
    exact ⟨o, hm, e1.1, hz, same⟩
  · have different : (o.p.attachedPl != some q) = true := by simpa using same
    simp only [attachPG, ho, eligible, different,
      Bool.and_self, ite_true, attachStamped, onObj, List.mem_map]
    exact ⟨attachPF g q o, ⟨o, hm, by simp [e1.1, hz]⟩, e1.1, hz, rfl⟩

/-! ## 303.4f/g, 301.5e: "put card t onto the battlefield attached to h" (not by resolving) -/

/-- the card t (anywhere but the stack) -/
def findCard (g : Game) (t : Nat) : Option GO := g.objs.find? fun o => o.zone != .stack && o.p.id == t

/-- the card as the new object it will be (its id = the fresh counter) -/
def asNew (g : Game) (o : GO) : GO := { o with p := { o.p with id := g.fresh } }

def mvBf0 (g : Game) (t : Nat) : Game := moveFirst (fun o => o.zone != .stack && o.p.id == t) .battlefield g

/-- 614.12 (R28, GAPS 326): the "enters tapped / with counters" replacements in force applied to the
object that just entered as id g0.fresh (only tapped and +1/+1 counters change; entT/entP1 read the
entering object) -/
def entFix (g0 : Game) (x : GO) : GO :=
  if x.p.id == g0.fresh && x.zone == .battlefield then { x with p := entO g0 x .battlefield x.p } else x

/-- Read ahead may be chosen for an existing card before its battlefield
identity is allocated. Carry that choice through this move's zone event
for the entry replacement. An entry already keyed by the new identity
remains usable when there is no choice for the card before the move. -/
def entryChoiceInput (before moved : Game) : Game :=
  match moved.evs.getLast? with
  | some (.zone old new _ .battlefield) =>
    if new = before.fresh then
      match ((before.ext 65).filter (fun row => row.head? == some (old : Int))).getLast? with
      | some [_, choice] =>
        let ext := fun tag => if tag = 65 then before.ext tag ++ [[(new : Int), choice]] else before.ext tag
        { before with ext }
      | _ => before
    else before
  | _ => before

@[simp] theorem entryChoiceInput_fresh (before moved : Game) :
    (entryChoiceInput before moved).fresh = before.fresh := by
  unfold entryChoiceInput
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- Apply entry replacements and record the counters of the object just moved onto the battlefield. -/
def entFixGame (g0 g : Game) : Game :=
  let objects := g.objs.map (entFix (entryChoiceInput g0 g))
  let entrant := objects.find? (fun o => o.p.id == g0.fresh && o.zone == .battlefield)
  { g with
    objs := objects
    ext := fun tag => if tag = counterStampTag ∨ tag = battlefieldEntryTag ∨ tag = entryCounterPlacerTag then
      match entrant with
      | some o => battlefieldEntryExt o.p g.cleanups g.ext tag
      | none => g.ext tag
      else g.ext tag }

@[simp] theorem entFixGame_objs (g0 g : Game) :
    (entFixGame g0 g).objs = g.objs.map (entFix (entryChoiceInput g0 g)) := rfl

theorem entFixGame_stamp (g0 g : Game) (o : GO)
    (found : (g.objs.map (entFix (entryChoiceInput g0 g))).find? (fun o => o.p.id == g0.fresh && o.zone == .battlefield) = some o)
    (kind : Int) (present : kind ∈ entryCounterKinds o.p) :
    [Int.ofNat o.p.id, kind, Int.ofNat o.p.ts] ∈ (entFixGame g0 g).ext counterStampTag := by
  simpa only [entFixGame, found, true_or, if_true, battlefieldEntryExt_counters] using entryCounterExt_record o.p g.ext kind present

theorem entFixGame_counter_placer (g0 g : Game) (o : GO)
    (found : (g.objs.map (entFix (entryChoiceInput g0 g))).find? (fun o => o.p.id == g0.fresh && o.zone == .battlefield) = some o)
    (kind : Int) (present : kind ∈ entryCounterKinds o.p) :
    [(o.p.id : Int), kind, (entryCounterPlacer o.p g.ext kind : Int)] ∈
      (entFixGame g0 g).ext entryCounterPlacerTag := by
  simpa [entFixGame, found, entryCounterPlacerTag, counterStampTag, battlefieldEntryTag] using
    battlefieldEntryExt_placer o.p g.cleanups g.ext kind present

/-- an effect putting card t onto the battlefield (400.7 new object, 614.12 entry replacements) -/
def mvBf (g : Game) (t : Nat) : Game :=
  if (mvBf0 g t).fresh = g.fresh then mvBf0 g t else entFixGame g (mvBf0 g t)

@[simp] theorem entFix_zone (g0 : Game) (x : GO) : (entFix g0 x).zone = x.zone := by unfold entFix; split <;> rfl
@[simp] theorem entFix_id (g0 : Game) (x : GO) : (entFix g0 x).p.id = x.p.id := by unfold entFix entO; split <;> simp
@[simp] theorem entFix_token (g0 : Game) (x : GO) : (entFix g0 x).token = x.token := by unfold entFix; split <;> rfl
@[simp] theorem entFix_owner (g0 : Game) (x : GO) : (entFix g0 x).owner = x.owner := by unfold entFix; split <;> rfl
@[simp] theorem entFix_ctrl (g0 : Game) (x : GO) : (entFix g0 x).p.ctrl = x.p.ctrl := by unfold entFix entO; split <;> simp
@[simp] theorem entFix_attached (g0 : Game) (x : GO) : (entFix g0 x).p.attached = x.p.attached := by unfold entFix entO; split <;> simp
theorem entFix_old (g0 : Game) (x : GO) (h : x.p.id ≠ g0.fresh) : entFix g0 x = x := by
  unfold entFix; simp [h]

theorem mvBf_cases (g : Game) (t : Nat) :
    mvBf g t = mvBf0 g t ∨ mvBf g t = entFixGame g (mvBf0 g t) := by
  unfold mvBf; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mvBf_mem (g : Game) (t : Nat) (o : GO) (h : o ∈ (mvBf g t).objs) :
    ∃ y ∈ (mvBf0 g t).objs, o = y ∨ o = entFix (entryChoiceInput g (mvBf0 g t)) y := by
  rcases mvBf_cases g t with e | e <;> rw [e] at h
  · exact ⟨o, h, Or.inl rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact ⟨y, hy, Or.inr rfl⟩

@[simp] theorem mvBf_fresh (g : Game) (t : Nat) : (mvBf g t).fresh = (mvBf0 g t).fresh := by
  rcases mvBf_cases g t with e | e <;> rw [e] <;> rfl

theorem mvBf_idz (g : Game) (t : Nat) :
    (mvBf g t).objs.map (fun o => (o.p.id, o.zone)) = (mvBf0 g t).objs.map (fun o => (o.p.id, o.zone)) := by
  rcases mvBf_cases g t with e | e <;> rw [e]
  simp only [entFixGame_objs, List.map_map]; apply List.map_congr_left; intro o _; simp

/-- 614.12/614.1c (R30, GAPS 326 rest): an effect moving a card to zone z: if z is the battlefield,
the object that just entered (id g0.fresh) gets the "enters tapped / with counters" replacements
in force (as mvBf); any other zone: unchanged -/
def entZ (z : Zone) (g0 g : Game) : Game :=
  if z = .battlefield ∧ g.fresh ≠ g0.fresh then entFixGame g0 g else g

theorem entZ_cases (z : Zone) (g0 g : Game) :
    entZ z g0 g = g ∨ entZ z g0 g = entFixGame g0 g := by
  unfold entZ; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem entZ_mem (z : Zone) (g0 g : Game) (o : GO) (h : o ∈ (entZ z g0 g).objs) :
    ∃ y ∈ g.objs, o = y ∨ o = entFix (entryChoiceInput g0 g) y := by
  rcases entZ_cases z g0 g with e | e <;> rw [e] at h
  · exact ⟨o, h, Or.inl rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact ⟨y, hy, Or.inr rfl⟩

theorem entZ_idz (z : Zone) (g0 g : Game) :
    (entZ z g0 g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  rcases entZ_cases z g0 g with e | e <;> rw [e]
  simp only [entFixGame_objs, List.map_map]; apply List.map_congr_left; intro o _; simp

theorem entZ_other (z : Zone) (g0 g : Game) (h : z ≠ .battlefield) : entZ z g0 g = g := by
  unfold entZ; rw [if_neg (fun e => h e.1)]

theorem entZ_ctleffs (z : Zone) (g0 g : Game) : (entZ z g0 g).ctleffs = g.ctleffs := by
  rcases entZ_cases z g0 g with e | e <;> rw [e] <;> rfl
theorem entZ_fcast (z : Zone) (g0 g : Game) : (entZ z g0 g).fcast = g.fcast := by
  rcases entZ_cases z g0 g with e | e <;> rw [e] <;> rfl
theorem entZ_outside (z : Zone) (g0 g : Game) : (entZ z g0 g).outside = g.outside := by
  rcases entZ_cases z g0 g with e | e <;> rw [e] <;> rfl

private def entryHostLegal (g : Game) (card host : GO) : Bool :=
  let incoming := asNew g card
  attachLegal incoming host &&
    attachmentHostInRange g { incoming.p with ctrl := entCtl g card .battlefield } host.p

/-- 303.4g / 301.5e: an Aura that can't legally enchant h stays where it is; an Equipment or
Fortification enters unattached; otherwise it enters attached (attachG on the new object) -/
def putOnto (g : Game) (t h : Nat) : Game :=
  match findCard g t, findBf g h with
  | some o, some hh =>
    if entryHostLegal g o hh then attachG (mvBf g t) g.fresh h
    else if o.p.aura then g else mvBf g t
  | some o, none => if o.p.aura then g else mvBf g t
  | none, _ => g

/-- 303.4f: the legal hosts for card t as it enters (permanents on the battlefield) -/
def hostOkFor (g : Game) (t h : Nat) : Bool :=
  match findCard g t, findBf g h with
  | some o, some hh => entryHostLegal g o hh
  | _, _ => false

/-- 303.4f: the player's choice (Game.hostC) when it is legal; a choice must be legal, so an
illegal one is replaced by the first legal permanent; if none is legal it stays as chosen and
303.4g keeps the Aura in its zone -/
def pickHost (g : Game) (t : Nat) : Nat :=
  if hostOkFor g t (g.hostC t) then g.hostC t else
  match ((g.objs.filter onBf).map (·.p.id)).find? (hostOkFor g t) with
  | some h => h
  | none => g.hostC t

theorem putOnto_cases (g : Game) (t h : Nat) :
    putOnto g t h = g ∨ putOnto g t h = mvBf g t ∨ putOnto g t h = attachG (mvBf g t) g.fresh h := by
  unfold putOnto; split
  · split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- THEOREM (303.4g): an Aura card that can't legally enchant h is not put onto the battlefield;
it stays in its zone (the game is unchanged) -/
theorem putOnto_aura_stays (g : Game) (t h : Nat) (o hh : GO) (ho : findCard g t = some o)
    (hb : findBf g h = some hh) (ha : o.p.aura = true)
    (hl : attachLegal (asNew g o) hh = false) : putOnto g t h = g := by
  simp [putOnto, entryHostLegal, ho, hb, hl, ha]

/-- THEOREM (301.5e/GAP 45): an Equipment that can't legally be attached to h enters unattached -/
theorem putOnto_equip_unattached (g : Game) (t h : Nat) (o hh : GO) (ho : findCard g t = some o)
    (hb : findBf g h = some hh) (ha : o.p.aura = false)
    (hl : attachLegal (asNew g o) hh = false) : putOnto g t h = mvBf g t := by
  simp [putOnto, entryHostLegal, ho, hb, hl, ha]

theorem putOnto_out_of_range (g : Game) (card host : Nat) (a h : GO)
    (found : findCard g card = some a) (target : findBf g host = some h)
    (outside : attachmentHostInRange g { (asNew g a).p with ctrl := entCtl g a .battlefield } h.p = false) :
    putOnto g card host = (if a.p.aura then g else mvBf g card) := by
  simp [putOnto, entryHostLegal, found, target, outside]

end CR.Gm

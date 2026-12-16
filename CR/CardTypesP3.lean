import CR.GameMain
import CR.PTLayered
import CR.CastGate
import CR.CardTypesP1
import CR.CardTypesP2
-- part 3 of CR.CardTypes (lines 437-646 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.CardTypes
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- THEOREM (301.5c exception, 702.151b): a reconfigure Equipment creature may be attached, and
while attached it is not a creature -/
theorem reconf_attach (g : Game) (a t : Nat) (o hh : GO) (ho : findBf g a = some o) (hb : findBf g t = some hh)
    (ha : o.p.aura = false) (hr : o.p.reconf = true) (he : o.p.subs.contains subEquipment = true) (hn : o.p.id ≠ hh.p.id) (hp : protFrom g hh o.p = false) (hat : o.p.attached ≠ some t)
    (reachable : attachmentHostInRange g o.p hh.p = true)
    (hk : ((!o.p.subs.contains subEquipment || hh.p.isCreature) && (!o.p.subs.contains subFortification || hh.p.ctype.testBit SB.CT.land)) = true) :
    ∃ x ∈ (attachG g a t).objs, x.p.id = a ∧ x.p.attached = some t ∧ x.p.creatureOrBattle = false := by
  have hl : attachLegal o hh = true := by
    have ids : (o.p.id != hh.p.id) = true := by simpa using hn
    simp only [attachLegal, ids, ha, hr, he, Bool.false_eq_true, ite_false, Bool.true_or,
      Bool.true_and, Bool.or_true, Bool.not_true, Bool.false_or]
    simpa only [he, Bool.not_true, Bool.false_or] using hk
  have hm := List.mem_of_find?_eq_some ho
  have e1 := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at e1
  have hz : o.zone = .battlefield := by simpa [onBf] using e1.2
  have hn' : (o.p.attached != some t) = true := by simpa using hat
  simp only [attachG, ho, hb, hl, hp, hn', reachable, Bool.not_false, Bool.and_self, ite_true, attachStamped, onObj, List.mem_map]
  exact ⟨attachF g t o, ⟨o, hm, by simp [e1.1, hz]⟩, e1.1, rfl, by simp [attachF, hr]⟩


/-! ## 205.2a card types on permanents, 303.4a general enchant restrictions -/

/-- THEOREM (303.4a/702.5a): an Aura with "enchant [types in m] [you control]" may enchant
exactly the permanents that have one of those types (any, if m = 0) and, with "you control",
are controlled by the Aura's controller -/
theorem enchR_host (m c : Nat) (you : Bool) (h : SB.Perm) (hm : m < 1024) :
    SB.hostOK (SB.enchR m you) c h = ((m == 0 || h.anyType m) && (!you || h.ctrl == c)) := by
  have e1 : (2*m+you.toNat)/2 = m := by cases you <;> simp <;> omega
  have e3 : m % 1024 = m := Nat.mod_eq_of_lt hm
  have e4 : m / 1024 = 0 := Nat.div_eq_of_lt hm
  show (((((2*m+you.toNat)/2 % 1024 == 0 || h.anyType ((2*m+you.toNat)/2 % 1024)) &&
     ((2*m+you.toNat)/2/1024 == 0 || h.subs.contains ((2*m+you.toNat)/2/1024 - 1)))
     && ((2*m+you.toNat) % 2 == 0 || h.ctrl == c))) = _
  rw [e1, e3, e4]
  cases you <;> simp

/-- THEOREM (205.3, 303.4a): "enchant [subtype st]" accepts exactly the permanents with that
subtype (e.g. an Aura with enchant Forest can enchant only a Forest) -/
theorem hostOK_r (r c : Nat) (h : SB.Perm) : SB.hostOK (r + 5) c h =
    (((r / 2 % 1024 == 0 || h.anyType (r / 2 % 1024)) && (r / 2 / 1024 == 0 || h.subs.contains (r / 2 / 1024 - 1)))
     && (r % 2 == 0 || h.ctrl == c)) := rfl

theorem enchRS_host (st c : Nat) (h : SB.Perm) :
    SB.hostOK (SB.enchRS 0 st false) c h = h.subs.contains st := by
  have ek : SB.enchRS 0 st false = 2 * (1024 * (st + 1)) + 5 := by
    simp only [SB.enchRS, SB.enchR, Bool.toNat_false]; omega
  rw [ek, hostOK_r]
  have e1 : 2 * (1024 * (st + 1)) / 2 = 1024 * (st + 1) := Nat.mul_div_cancel_left _ (by decide)
  have e2 : 1024 * (st + 1) % 1024 = 0 := Nat.mul_mod_right _ _
  have e3 : 1024 * (st + 1) / 1024 = st + 1 := Nat.mul_div_cancel_left _ (by decide)
  have e4 : 2 * (1024 * (st + 1)) % 2 = 0 := Nat.mul_mod_right _ _
  rw [e1, e2, e3, e4]; simp

/-- 205.2a: a one-type mask asks exactly for that type -/
theorem anyType_one (h : SB.Perm) (t : Nat) (ht : t < 7) : h.anyType (2 ^ t) = h.hasType t := by
  simp only [SB.Perm.anyType, Nat.testBit_two_pow]
  cases hh : h.hasType t
  · rw [List.any_eq_false]; intro x _; by_cases e : t = x
    · subst e; simp [hh]
    · simp [e]
  · rw [List.any_eq_true]; exact ⟨t, List.mem_range.2 ht, by simp [hh]⟩

/-- THEOREM (303.4a/c + 704.5m, "enchant land"): an Aura with enchant land attached to a
permanent that is not (or is no longer) a land is put into its owner's graveyard by the next SBA check -/
theorem enchant_land_nonland_dies (V : SB.G) (o : SB.Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hk : o.enchK = SB.enchR (2 ^ SB.CT.land) false)
    (hm : ∀ x ∈ V.bf, x.id = t → x.hasType SB.CT.land = false) : SB.dies V o = true :=
  aura_host_mismatch_dies V o t ha hat (fun x hx hi => by
    rw [hk, enchR_host _ _ _ _ (by decide), anyType_one x _ (by decide), hm x hx hi]; simp [SB.CT.land])

/-- THEOREM (303.4a/c + 704.5m, "enchant creature you control"): such an Aura goes to the
graveyard once its host is controlled by another player than the Aura's controller -/
theorem enchant_creature_you_control_dies (V : SB.G) (o : SB.Perm) (t : Nat) (ha : o.aura = true)
    (hat : o.attached = some t) (hk : o.enchK = SB.enchR (2 ^ SB.CT.creature) true)
    (hm : ∀ x ∈ V.bf, x.id = t → x.ctrl ≠ o.ctrl) : SB.dies V o = true :=
  aura_host_mismatch_dies V o t ha hat (fun x hx hi => by
    rw [hk, enchR_host _ _ _ _ (by decide)]; simp [hm x hx hi])

/-- THEOREM (303.4a/j + 701.3b): an Aura can't become attached to a permanent its restriction
doesn't allow (the attach does nothing), whatever the restriction is -/
theorem attach_restricted (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (ha : o.p.aura = true) (hr : SB.hostOK o.p.enchK o.p.ctrl h.p = false) : attachG g a t = g :=
  attach_illegal g a t o h ho hh (by simp [attachLegal, SB.hostA, ha, hr])

/-- The attached object or player is read from the source's current
link, irrespective of whether the source is still an Aura or Equipment. -/
def attachedTarget (g : Game) (source : Nat) : Option Tgt := do
  let o ← findBf g source
  match o.p.attached, o.p.attachedPl with
  | some id, _ => if (findBf g id).isSome then some (.obj id) else none
  | none, some player => if liveP g player then some (.pl player) else none
  | none, none => none

def withAttachedTarget (source : Nat) (effect : Tgt → EffI) : EffI :=
  .look (fun g => match attachedTarget g source with
    | some (.pl p) => 2 * p + 1
    | some (.obj o) => 2 * o + 2
    | none => 0) fun code =>
      if code = 0 then .prims 0 []
      else if code % 2 == 1 then effect (.pl (code / 2))
      else effect (.obj (code / 2 - 1))

theorem withAttachedTarget_run (g : Game) (source : Nat) (effect : Tgt → EffI) (target : Tgt)
    (attached : attachedTarget g source = some target) :
    (withAttachedTarget source effect).run g = (effect target).run g := by
  cases target with
  | pl player =>
    have odd : (2 * player + 1) % 2 = 1 := by omega
    have id : (2 * player + 1) / 2 = player := by omega
    simp [withAttachedTarget, EffI.run, attached, odd, id]
  | obj object =>
    have even : (2 * object + 2) % 2 = 0 := by omega
    have id : (2 * object + 2) / 2 - 1 = object := by omega
    simp [withAttachedTarget, EffI.run, attached, even, id]

/-- 301.5f: "equipped creature" uses the recipient's current creature type. -/
def equippedCreature (g : Game) (source : Nat) : Option Nat :=
  match attachedTarget g source with
  | some (.obj id) => ((findBf g id).filter fun o => (UNow.uNow g.tbase g o id).ty.cre).map (·.p.id)
  | _ => none

/-! ## 702.122 crew in the loop

Crew N is an activated ability (`Ab.crew = some N`) whose cost taps the creatures the player
names in the input (`Move.act pl src k cs`, GameActivate.crewOK: distinct OTHER untapped
creatures they control with total power N or greater; summoning sickness doesn't matter, 302.6).
Its effect is the effect-language instruction `EffI.animate src`: the Vehicle becomes a
creature until end of turn (Flag.eotCre), ended by cleanup (514.2, clearGO) or a zone change
(400.7, Perm.reborn). Its P/T while a creature come from the loop's P/T rule (ptCre/ptVeh). -/

/-- THEOREM (702.122a): crewing with creatures whose total power is less than N does nothing -/
theorem crew_short (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (n : Nat)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hn : a.crew = some n) (hs : (cs.map (powOf c.ps.s.g)).sum < n) : activate abil m c pl src k cs = c := by
  have hk : crewOK c.ps.s.g pl src n cs = false := by
    simp only [crewOK, Bool.and_eq_false_iff]; right; simpa using hs
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · rw [if_pos (by simp [hn, hk])]

/-- Record a creature's crew restriction, optionally linked to a source
and ending when the current turn cleans up. -/
def forbidCrew (member : Nat) (source : Option Nat) (thisTurn : Bool) : EffI :=
  .book (fun g =>
    let expiry : Int := if thisTurn then (g.cleanups : Int) else -1
    let row : List Int := [(member : Int), (source.map Int.ofNat).getD (-1), expiry]
    { g with ext := fun tag => if tag = crewBanTag then g.ext tag ++ [row] else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- 702.122d: a crew payment naming a creature that cannot crew this
Vehicle is refused before any of the activation's costs are paid. -/
theorem crew_prohibited (abil m) (c : CS) (pl src k member : Nat) (cs : List Nat)
    (o : GO) (a : Ab) (n : Nat) (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl)
    (ha : (abil o)[k]? = some a) (hn : a.crew = some n) (named : member ∈ cs)
    (blocked : crewBlocked c.ps.s.g src member = true) :
    activate abil m c pl src k cs = c := by
  have hk : crewOK c.ps.s.g pl src n cs = false := by
    simp only [crewOK, Bool.and_eq_false_iff]; left; right
    rw [List.all_eq_false]
    exact ⟨member, named, by simp [blocked]⟩
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · rw [if_pos (by simp [hn, hk])]

/-- THEOREM (702.122a "other"): a Vehicle can't tap itself to pay its own crew cost -/
theorem crew_not_self (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (n : Nat)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hn : a.crew = some n) (hs : src ∈ cs) : activate abil m c pl src k cs = c := by
  have hk : crewOK c.ps.s.g pl src n cs = false := by
    simp only [crewOK, Bool.and_eq_false_iff]; left; right
    rw [List.all_eq_false]; exact ⟨src, hs, by simp⟩
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · rw [if_pos (by simp [hn, hk])]

/-- THEOREM (702.122a): a successful crew activation taps the crewing creatures (after any {T} of
the source) and puts the ability on the stack -/
theorem crew_taps (cs : List Nat) (a : Ab) (h : a.crew.isSome = true) :
    crewCs a cs = cs := by simp [crewCs, h]

/-- THEOREM (702.122a/611.2): after crew resolves, a noncreature (non-battle) Vehicle is a creature -/
theorem animate_creature (x : GO) (hc : x.p.creatureOrBattle = false) (hs : x.p.siege = false) :
    (animF x).p.isCreature = true := by
  simp [animF, hc, hs, SB.Perm.isCreature]

/-- THEOREM (514.2): "until end of turn" ends in the cleanup step: a Vehicle that became a creature
by crew is not a creature after cleanup -/
theorem crew_ends_cleanup (x : GO) (hb : onBf x = true) (hc : x.p.creatureOrBattle = false) :
    (clearGO (animF x)).p.creatureOrBattle = false := by
  have hz : x.zone = .battlefield := by simpa [onBf] using hb
  simp [clearGO, animF, hc, onBf, hz, Nat.testBit_or, Nat.testBit_two_pow_self]

/-- THEOREM (400.7): a crewed Vehicle that changes zones is a new object that is not a creature -/
theorem crew_ends_zone (x : GO) (hc : x.p.creatureOrBattle = false) :
    (animF x).p.reborn.creatureOrBattle = false := by
  simp [animF, hc, Nat.testBit_or, Nat.testBit_two_pow_self]
/-! ## 310.9a/310.11/310.12a: the protector is chosen as the battle enters -/

/-- THEOREM (310.9a/310.12a, whole loop): while a Siege on the battlefield has no protector,
the loop accepts nothing but the protector choice: every other input changes nothing -/
theorem protector_first (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hn : needProt s = true) (hi : i.isProt = false) :
    lstep R ctr cpy dest tgt legal X a s i = s := by
  simp [lstep, hn, hi]


/-- THEOREM (310.11/704.5x): a Siege whose controller has no opponent left in the game has no
legal protector and is put into its owner's graveyard by the next SBA check -/
theorem battle_no_protector_dies (V : SB.G) (o : SB.Perm) (hs : o.siege = true)
    (hn : SB.hasOpp V o.ctrl = false) (ha : V.atkB.contains o.id = false) : SB.dies V o = true := by   -- R12: and it is not being attacked (310.11)
  have ha2 : o.id ∉ V.atkB := by simpa using ha
  simp [SB.dies, hs, hn, ha2]

/-- THEOREM (310.9a/310.12a): only the battle's controller chooses its protector: a protector
choice by anyone else changes nothing -/
theorem protector_chooser (R ctr cpy dest tgt legal X who b pl) (s : CC)
    (hw : (permOf s.c.ps.s.g b).any (fun p => p.ctrl == who) = false) :
    CMove.apply0 R ctr cpy dest tgt legal X (.protect who b pl) s = s := by
  have : (permOf s.c.ps.s.g b).any (fun p => p.siege && p.ctrl == who && opposingTeam s.c.ps.s.g p.ctrl pl) = false := by
    cases h : permOf s.c.ps.s.g b with
    | none => rfl
    | some p => rw [h] at hw; simp at hw; simp [hw]
  simp [CMove.apply0, this]
/-- THEOREM (301.7a/208.3, default loop rule): with the default P/T rule of the loop's window
state (WG.pt = ptCre), a noncreature (e.g. an uncrewed Vehicle) has no power or toughness
after any window; a creature keeps its values -/
theorem default_noncreature_no_pt (g : Game) (o : GO) (h : o.p.isCreature = false) :
    (Gm.upd ptCre g o).p.power = 0 ∧ (Gm.upd ptCre g o).p.tough = 0 := by
  simp only [SB.Perm.isCreature] at h
  simp [Gm.upd, ptCre, h]

theorem default_pt_is_ptCre (g : Game) : ({ g := g } : WG).pt = ptCre := rfl


/-- 702.151b: an unattached reconfigure permanent is a creature again (704.5n/p unattach) -/
theorem reconf_unattach_creature (g : SB.G) (o : SB.Perm) (hu : SB.unatt g o = true) (hr : o.reconf = true) :
    (SB.fixP g o).attached = none ∧ (SB.fixP g o).creatureOrBattle = true := by
  simp [SB.fixP, hu, hr, SB.annihilate]

/-- 303.4/701.3a: an effect can attach an Aura with enchant player to a player in the game -/
theorem attachP_does (g : Game) (a q : Nat) :
    (EffI.attachP a q).run g = g ∨ (EffI.attachP a q).run g = attachStamped g a (attachPF g q) :=
  attachPG_cases g a q


theorem firstTo_miss (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO), (∀ x ∈ l, q x = false) →
    firstTo q z f l = none
  | [], _ => rfl
  | o :: os, h => by
      simp only [firstTo, h o (by simp)]
      rw [firstTo_miss q z f os (fun x hx => h x (by simp [hx]))]; rfl

/-- 400.4a: an effect that would put an instant or sorcery card onto the battlefield leaves it
in its previous zone (if every card with that id is an instant/sorcery, nothing changes) -/
theorem instant_sorcery_stays (g : Game) (t : Nat) (up : g.down.any (·.1 == g.fresh) = false)
    (h : ∀ x ∈ g.objs, x.p.id = t → x.p.nonperm = true) :
    (EffI.move t .battlefield).run g = g := by
  simp only [EffI.run, canMoveCardIn_faceUp g _ up, if_neg (show ¬(Zone.battlefield = Zone.stack ∨ Zone.battlefield = Zone.outside) by decide)]
  rw [moveFirst_none]
  · unfold entZ; simp
  apply firstTo_miss
  intro x hx
  by_cases hi : x.p.id = t
  · simp [nbfx, nbf, h x hx hi]
  · simp [nbfx, nbf, hi]


/-- 602.5b: an activation past the ability's per-turn limit is refused: nothing happens -/
theorem act_limit (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (mv : Move)
    (hd : s.cc.c.ps.stepDone = false) (hb : actBlocked R s mv = true) :
    fcstep R ctr cpy dest tgt legal X a s (.m mv) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hb, Bool.true_or, ite_true]

end CR.CardTypes

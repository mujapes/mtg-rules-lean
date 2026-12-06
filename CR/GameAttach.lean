import CR.GameTap
import CR.GameCards
import CR.GameCombatStep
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

/-- 303.4d / 301.5c: may permanent `a` become attached to permanent `h` -/
def attachLegal (a h : GO) : Bool :=
  a.p.id != h.p.id &&
    (if a.p.aura then a.p.enchK != 4 && SB.hostA a.p h.p     -- 303.4a enchant restriction
     else !a.p.creatureOrBattle || a.p.reconf)                       -- 301.5c, reconfigure exception

def attachF (g : Game) (t : Nat) (x : GO) : GO :=
  -- 702.151b: an attached reconfigure permanent is not a creature
  { x with p := { x.p with attached := some t, ts := g.fresh, creatureOrBattle := x.p.creatureOrBattle && !x.p.reconf } }

def attachG (g : Game) (a t : Nat) : Game :=
  match findBf g a, findBf g t with
  | some o, some h => if attachLegal o h && !protFrom g h o.p && o.p.attached != some t then onObj g a (attachF g t) else g
  | _, _ => g

theorem attachG_cases (g : Game) (a t : Nat) : attachG g a t = g ∨ attachG g a t = onObj g a (attachF g t) := by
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
    (hl : attachLegal o h = true) (hp : protFrom g h o.p = false) (hn : o.p.attached ≠ some t) :
    ∃ x ∈ (attachG g a t).objs, x.p.id = a ∧ x.zone = .battlefield ∧ x.p.attached = some t := by
  have hm := List.mem_of_find?_eq_some ho
  have e1 := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at e1
  have hz : o.zone = .battlefield := by simpa [onBf] using e1.2
  have hn' : (o.p.attached != some t) = true := by simpa using hn
  simp only [attachG, ho, hh, hl, hp, hn', Bool.not_false, Bool.and_self, ite_true, onObj, List.mem_map]
  exact ⟨attachF g t o, ⟨o, hm, by simp [e1.1, hz]⟩, e1.1, hz, rfl⟩

end CR.Gm

namespace CR.Gm
open CR

/-! ## 303.4 Auras enchanting players (enchant player, kind 4) -/

def attachPF (g : Game) (q : Nat) (x : GO) : GO :=
  { x with p := { x.p with attachedPl := some q, attached := none, ts := g.fresh } }

/-- attach Aura a to player q: only an Aura with enchant player, only a player of the game -/
def attachPG (g : Game) (a q : Nat) : Game :=
  match findBf g a with
  | some o => if o.p.aura && o.p.enchK == 4 && decide (q < g.pls.length) then onObj g a (attachPF g q) else g
  | none => g

theorem attachPF_id (g : Game) (q : Nat) (x : GO) : (attachPF g q x).p.id = x.p.id ∧ (attachPF g q x).zone = x.zone := ⟨rfl, rfl⟩

theorem attachPG_cases (g : Game) (a q : Nat) : attachPG g a q = g ∨ attachPG g a q = onObj g a (attachPF g q) := by
  unfold attachPG; split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- attach to a target: a permanent (attachG) or a player (attachPG) -/
def attachT (g : Game) (a : Nat) : Tgt → Game
  | .obj h => attachG g a h
  | .pl q => attachPG g a q

/-- what every attach does to the object: only attachment fields, timestamp, creature status -/
def AttF (f : GO → GO) : Prop :=
  ∀ x, (f x).p.id = x.p.id ∧ (f x).zone = x.zone ∧ (f x).token = x.token ∧ (f x).owner = x.owner ∧ (f x).p.ctrl = x.p.ctrl

theorem attachT_cases (g : Game) (a : Nat) (t : Tgt) : attachT g a t = g ∨ ∃ f, AttF f ∧ attachT g a t = onObj g a f := by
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
theorem attachPG_does (g : Game) (a q : Nat) (o : GO) (ho : findBf g a = some o) (ha : o.p.aura = true)
    (hk : o.p.enchK = 4) (hq : q < g.pls.length) :
    ∃ x ∈ (attachPG g a q).objs, x.p.id = a ∧ x.zone = .battlefield ∧ x.p.attachedPl = some q := by
  have hm := List.mem_of_find?_eq_some ho
  have e1 := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at e1
  have hz : o.zone = .battlefield := by simpa [onBf] using e1.2
  simp only [attachPG, ho, ha, hk, hq, beq_self_eq_true, decide_true, Bool.and_self, ite_true, onObj, List.mem_map]
  exact ⟨attachPF g q o, ⟨o, hm, by simp [e1.1, hz]⟩, e1.1, hz, rfl⟩

/-! ## 303.4f/g, 301.5e: "put card t onto the battlefield attached to h" (not by resolving) -/

/-- the card t (anywhere but the stack) -/
def findCard (g : Game) (t : Nat) : Option GO := g.objs.find? fun o => o.zone != .stack && o.p.id == t

/-- the card as the new object it will be (its id = the fresh counter) -/
def asNew (g : Game) (o : GO) : GO := { o with p := { o.p with id := g.fresh } }

def mvBf (g : Game) (t : Nat) : Game := moveFirst (fun o => o.zone != .stack && o.p.id == t) .battlefield g

/-- 303.4g / 301.5e: an Aura that can't legally enchant h stays where it is; an Equipment or
Fortification enters unattached; otherwise it enters attached (attachG on the new object) -/
def putOnto (g : Game) (t h : Nat) : Game :=
  match findCard g t, findBf g h with
  | some o, some hh =>
    if attachLegal (asNew g o) hh then attachG (mvBf g t) g.fresh h
    else if o.p.aura then g else mvBf g t
  | some o, none => if o.p.aura then g else mvBf g t
  | none, _ => g

/-- 303.4f: the legal hosts for card t as it enters (permanents on the battlefield) -/
def hostOkFor (g : Game) (t h : Nat) : Bool :=
  match findCard g t, findBf g h with
  | some o, some hh => attachLegal (asNew g o) hh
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
  simp [putOnto, ho, hb, hl, ha]

/-- THEOREM (301.5e/GAP 45): an Equipment that can't legally be attached to h enters unattached -/
theorem putOnto_equip_unattached (g : Game) (t h : Nat) (o hh : GO) (ho : findCard g t = some o)
    (hb : findBf g h = some hh) (ha : o.p.aura = false)
    (hl : attachLegal (asNew g o) hh = false) : putOnto g t h = mvBf g t := by
  simp [putOnto, ho, hb, hl, ha]

end CR.Gm

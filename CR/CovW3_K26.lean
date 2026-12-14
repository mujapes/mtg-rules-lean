import CR.KwTrigRes
import CR.DungeonLoop
/-!
# W3 K26: the monarch (726) and the initiative (727) as player designations with game-inherent triggers

Designations are extension-store rows (tag 63 monarch, 64 initiative: rows [player]; the effect that
gives the designation REPLACES the rows, so at most one player holds it, 726.3/727.3) and the event
Event.ext tag [player] ("becomes the monarch" / "takes the initiative"). The holder is read through
`holder`: the recorded player while still in the game, otherwise the active player if still in the
game (726.4/727.4: the designation passes as the holder leaves). Their inherent triggered abilities
are rows of the game-inherent trigger table (Game.gT, W3 hub): no source, controlled by the holder
when they trigger (gt_fires_iff).
-/
namespace CR.CovW3_K26
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes

def monTag : Nat := 63
def iniTag : Nat := 64

/-- player p is still in the game (the view's player list) -/
def inGame (pls : List SB.Pl) (p : Nat) : Bool := (pls[p]?).any (!·.lost)

/-- 726.4/727.4: the next player in turn order after seat a who is still in the game (none if nobody is) -/
def nextIn (pls : List SB.Pl) (a : Nat) : Option Nat :=
  ((List.range pls.length).map (fun d => (a + 1 + d) % pls.length)).find? (inGame pls)

/-- the holder of designation tag: the last recorded player if still in the game; else the active
player if still in the game (726.4/727.4); none if no effect ever gave it (726.1/727.1) -/
def holderV (ext : Nat → List (List Int)) (pls : List SB.Pl) (apl : Nat) (tag : Nat) : Option Nat :=
  match (ext tag).getLast? with
  | some (i :: _) => if inGame pls i.toNat then some i.toNat else if inGame pls apl then some apl else nextIn pls apl
  | _ => none

def holder (g : Game) (tag : Nat) : Option Nat := holderV g.ext g.pls g.apl tag
def holderG (v : GV) (tag : Nat) : Option Nat := holderV v.ext v.pls v.apl tag

/-- "p becomes the monarch" / "p takes the initiative": the record is replaced by [p], and the event logged -/
def giveB (tag p : Nat) (g : Game) : Game :=
  { g with ext := fun t => if t = tag then [[(p : Int)]] else g.ext t, evs := g.evs ++ [.ext tag [(p : Int)]] }
def giveE (tag p : Nat) : EffI := .book (giveB tag p) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- THEOREM (726.1, 727.1): with no record (no effect has made anyone the monarch / given the
initiative) there is no holder -/
theorem none_at_start (g : Game) (tag : Nat) (h : g.ext tag = []) : holder g tag = none := by
  simp [holder, holderV, h]

/-- THEOREM (726.3, 727.3, 727.5): after p becomes the monarch / takes the initiative, p (in the game)
is the only holder: the record is exactly [p] whatever it was, so the previous holder ceases to be it;
taking it again creates no second designation but logs the event again -/
theorem give_one (tag p : Nat) (g : Game) (hp : inGame g.pls p = true) :
    ((giveE tag p).run g).ext tag = [[(p : Int)]] ∧ holder ((giveE tag p).run g) tag = some p ∧
    ((giveE tag p).run g).evs = g.evs ++ [.ext tag [(p : Int)]] ∧ ((giveE tag p).run g).objs = g.objs := by
  refine ⟨by simp [giveE, EffI.run, giveB], ?_, rfl, rfl⟩
  simp [holder, holderV, giveE, EffI.run, giveB, hp]

/-- THEOREM (726.4, 727.4): if the holder has left the game, the active player (still in the game) holds
the designation from that moment on -/
theorem holder_left (g : Game) (tag : Nat) (i : Int) (rest : List Int) (hl : (g.ext tag).getLast? = some (i :: rest))
    (hout : inGame g.pls i.toNat = false) (ha : inGame g.pls g.apl = true) : holder g tag = some g.apl := by
  simp [holder, holderV, hl, hout, ha]

/-- THEOREM (726.5): when no one is the monarch, no player is "the monarch" for an effect -/
theorem no_holder (g : Game) (tag p : Nat) (h : holder g tag = none) : holder g tag ≠ some p := by
  rw [h]; simp

/-! ## 726.2: the monarch's inherent triggered abilities -/

/-- "At the beginning of the monarch's end step, that player draws a card" (step code 10) -/
def monDraw : GV → Event → List (Nat × Nat) := fun v e => match e with
  | .begin 10 ap => if holderG v monTag == some ap then [(ap, ap)] else []
  | _ => []

/-- the controller of object i in the view -/
def ctlV (v : GV) (i : Nat) : Option Nat := (v.objs.find? (fun o => o.p.id == i)).map (·.p.ctrl)

/-- "Whenever a creature deals combat damage to the monarch, its controller becomes the monarch"
(subject = the creature's controller) -/
def monSteal : GV → Event → List (Nat × Nat) := fun v e => match e with
  | .dmgPl src pl _ true => if holderG v monTag == some pl then (match ctlV v src with | some c => [(pl, c)] | none => []) else []
  | _ => []

/-- their effects for the table keys (subject x = ktX k) -/
def monDrawE (k : Nat × Nat) : EffI := .draw (ktX k)
def monStealE (k : Nat × Nat) : EffI := giveE monTag (ktX k)

/-- THEOREM (726.2): the draw ability triggers exactly at the beginning of the monarch's end step,
controlled by the monarch (no source) -/
theorem monDraw_iff (v : GV) (e : Event) (cx : Nat × Nat) :
    cx ∈ monDraw v e ↔ ∃ ap, e = .begin 10 ap ∧ holderG v monTag = some ap ∧ cx = (ap, ap) := by
  unfold monDraw; split
  · rename_i ap; constructor
    · intro h; split at h
      · rename_i hc; simp at h hc; exact ⟨ap, rfl, hc, h⟩
      · cases h
    · rintro ⟨a, ha, hh, rfl⟩; simp at ha; subst ha; simp [hh]
  · constructor
    · intro h; cases h
    · rintro ⟨a, rfl, _⟩; rename_i hh; exact absurd rfl (hh a)

/-- THEOREM (726.2, 726.3): the steal ability triggers exactly when a creature deals combat damage to
the monarch, controlled by the monarch, and makes the creature's controller the monarch -/
theorem monSteal_iff (v : GV) (e : Event) (cx : Nat × Nat) :
    cx ∈ monSteal v e ↔ ∃ src pl n c, e = .dmgPl src pl n true ∧ holderG v monTag = some pl ∧ ctlV v src = some c ∧ cx = (pl, c) := by
  unfold monSteal; split
  · rename_i src pl n; constructor
    · intro h; split at h
      · rename_i hc; simp at hc
        cases hcv : ctlV v src with
        | none => rw [hcv] at h; cases h
        | some c => rw [hcv] at h; simp at h; exact ⟨src, pl, n, c, rfl, hc, hcv, h⟩
      · cases h
    · rintro ⟨s, q, m, c, he, hh, hc, rfl⟩; simp at he; obtain ⟨rfl, rfl, rfl⟩ := he; simp [hh, hc]
  · constructor
    · intro h; cases h
    · rintro ⟨s, q, m, c, rfl, _⟩; rename_i hh; exact absurd rfl (hh s q m)

/-- THEOREM (726.2, 603.3a): with the row at index j of the inherent table, the trigger is collected
with no source object: controller = the monarch, stack key (subject, gtKey j monarch subject) -/
theorem monDraw_fires (g : Game) (j : Nat) (ht : g.gT[j]? = some monDraw) (ap : Nat) (hh : holderG g.view monTag = some ap) :
    (⟨ap, (ap, gtKey j ap ap)⟩ : Waiting (Nat × Nat)) ∈ gtFires g (.begin 10 ap) :=
  (gt_fires_iff g _ _).mpr ⟨j, monDraw, ht, (ap, ap), (monDraw_iff _ _ _).mpr ⟨ap, rfl, hh, rfl⟩, rfl⟩

theorem monSteal_fires (g : Game) (j : Nat) (ht : g.gT[j]? = some monSteal) (src pl n c : Nat)
    (hh : holderG g.view monTag = some pl) (hc : ctlV g.view src = some c) :
    (⟨pl, (c, gtKey j pl c)⟩ : Waiting (Nat × Nat)) ∈ gtFires g (.dmgPl src pl n true) :=
  (gt_fires_iff g _ _).mpr ⟨j, monSteal, ht, (pl, c), (monSteal_iff _ _ _).mpr ⟨src, pl, n, c, rfl, hh, hc, rfl⟩, rfl⟩

/-- THEOREM (726.2): the steal ability's effect makes that controller the (only) monarch -/
theorem monSteal_eff (k : Nat × Nat) (g : Game) (hp : inGame g.pls (ktX k) = true) :
    holder ((monStealE k).run g) monTag = some (ktX k) := (give_one monTag (ktX k) g hp).2.1

/-! ## 727.2: the initiative's inherent triggered abilities -/

/-- "Whenever you take the initiative, venture into Undercity" (the taking event, 727.5: also when
already holding it) -/
def iniTake : GV → Event → List (Nat × Nat) := fun _ e => match e with
  | .ext t [p] => if t == iniTag && decide (0 ≤ p) then [(p.toNat, p.toNat)] else []
  | _ => []

/-- The initiative's combat-damage ability is controlled by its holder.
The grouped event provides the player who will take it as the subject. -/
def iniSteal : GV → Event → List (Nat × Nat) := fun v e => match e with
  | .ext tag [recipient, attacker] =>
    if tag == GameValidAll.combatHitGroupTag && decide (0 ≤ recipient ∧ 0 ≤ attacker) &&
      holderG v iniTag == some recipient.toNat then [(recipient.toNat, attacker.toNat)]
    else []
  | _ => []

def iniStealE (k : Nat × Nat) : EffI := giveE iniTag (ktX k)

theorem iniSteal_match (v : GV) (recipient controller : Nat)
    (holder : holderG v iniTag = some recipient) :
    iniSteal v (.ext GameValidAll.combatHitGroupTag [(recipient : Int), (controller : Int)]) =
      [(recipient, controller)] := by
  simp [iniSteal, holder]

theorem iniSteal_fires (g : Game) (j recipient controller : Nat) (ht : g.gT[j]? = some iniSteal)
    (holder : holderG g.view iniTag = some recipient) :
    (⟨recipient, (controller, gtKey j recipient controller)⟩ : Waiting (Nat × Nat)) ∈
      gtFires g (.ext GameValidAll.combatHitGroupTag [(recipient : Int), (controller : Int)]) :=
  (gt_fires_iff g _ _).mpr
    ⟨j, iniSteal, ht, (recipient, controller), by simp [iniSteal_match _ _ _ holder], rfl⟩

theorem iniSteal_eff (k : Nat × Nat) (g : Game) (living : inGame g.pls (ktX k) = true) :
    holder ((iniStealE k).run g) iniTag = some (ktX k) :=
  (give_one iniTag (ktX k) g living).2.1

/-- "At the beginning of your upkeep, venture into Undercity" (the initiative holder's upkeep, step code 1) -/
def iniUpk : GV → Event → List (Nat × Nat) := fun v e => match e with
  | .begin 1 ap => if holderG v iniTag == some ap then [(ap, ap)] else []
  | _ => []

/-- THEOREM (727.2, 727.5): taking the initiative (also again) triggers the first ability, controlled
by the player who took it -/
theorem iniTake_on_give (p : Nat) (v : GV) : (p, p) ∈ iniTake v (.ext iniTag [(p : Int)]) := by
  simp [iniTake]

/-- THEOREM (727.2): the upkeep ability triggers exactly at the beginning of the holder's upkeep -/
theorem iniUpk_iff (v : GV) (e : Event) (cx : Nat × Nat) :
    cx ∈ iniUpk v e ↔ ∃ ap, e = .begin 1 ap ∧ holderG v iniTag = some ap ∧ cx = (ap, ap) := by
  unfold iniUpk; split
  · rename_i ap; constructor
    · intro h; split at h
      · rename_i hc; simp at h hc; exact ⟨ap, rfl, hc, h⟩
      · cases h
    · rintro ⟨a, ha, hh, rfl⟩; simp at ha; subst ha; simp [hh]
  · constructor
    · intro h; cases h
    · rintro ⟨a, rfl, _⟩; rename_i hh; exact absurd rfl (hh a)

/-- Both initiative abilities use Undercity as the initial quality.
When a dungeon is already in command, the player supplies the ordinary room
or replacement dungeon choice. -/
def iniVenture (ds : Nat → Dng.Dungeon) (undercity nxt : Nat) (k : Nat × Nat)
    (owns : Nat → List Nat := fun _ => [undercity]) (pick : Nat := undercity) : EffI :=
  DungeonLoop.ventureInto ds owns (· == undercity) (ktX k) pick nxt

/-- 727.2 and 701.49a: an initiative venture only changes that player's dungeon state. -/
theorem iniVenture_eff (ds : Nat → Dng.Dungeon) (u nxt : Nat) (k : Nat × Nat) (g : Game) (q : Nat)
    (hq : q ≠ ktX k) (owns : Nat → List Nat := fun _ => [u]) (pick : Nat := u) :
    DungeonLoop.stOf ((iniVenture ds u nxt k owns pick).run g) q = DungeonLoop.stOf g q ∧
      ((iniVenture ds u nxt k owns pick).run g).objs = g.objs := by
  unfold iniVenture
  by_cases good : DungeonLoop.ventureIntoLegal ds owns (· == u) (ktX k) pick g = true
  · simpa [DungeonLoop.ventureInto, EffI.run, good] using
      And.intro (DungeonLoop.run_other ds (ktX k) pick nxt g q hq)
        (DungeonLoop.run_objs ds (ktX k) pick nxt g)
  · simp [DungeonLoop.ventureInto, EffI.run, good, runPrims]

end CR.CovW3_K26

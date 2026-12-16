import CR.KwAddPaid
/-!
# Sweep: what a permanent knows about the spell it was, and X (400.7d, 107.3m, 107.3c)

A permanent spell resolving onto the battlefield (GameValidStack.moveStackObj) becomes a new object and
logs the zone event stack -> battlefield (old id, new id); the cast's records keyed by the spell id
(Game.spent: mana spent, Game.altp: alternative cost, Game.addp: additional costs, ext 55: [spell, X,
mode]) are not touched by the move, so the permanent reads them through the link (KwAddPaid.spellOfPerm).
-/
namespace CR.CovSweep_Cast
open CR CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack CR.KwAddPaid

/-- the mana spent to cast the spell permanent n came from (0 if none) -/
def permSpent (g : Game) (n : Nat) : Nat :=
  match spellOfPerm g n with
  | some t => (g.spent.lookup t).getD 0
  | none => 0

/-- the alternative cost paid for the spell permanent n came from -/
def permAlt (g : Game) (n : Nat) : Option Nat :=
  match spellOfPerm g n with
  | some t => g.altp.lookup t
  | none => none

/-- X chosen for spell t (the [spell, X, mode] row the cast wrote, ext 55) -/
def xOf (g : Game) (t : Nat) : Int := (((g.ext 55).find? (fun r => r.head? == some (Int.ofNat t))).bind (fun r => r[1]?)).getD 0

/-- X of the spell permanent n came from (what its enters ability refers to) -/
def permX (g : Game) (n : Nat) : Int :=
  match spellOfPerm g n with
  | some t => xOf g t
  | none => 0

theorem move_records (g : Game) (t : Nat) :
    (moveStackObj g t .battlefield).spent = g.spent ∧ (moveStackObj g t .battlefield).altp = g.altp ∧
    (moveStackObj g t .battlefield).ext 55 = g.ext 55 := by
  unfold moveStackObj; split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, by rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]; simp [battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, entryCounterExt, carrySpellPrevention, carryResolvingAbilities, lsTag, ReplGame.rTag, counterStampTag]⟩

/-- THEOREM (400.7d): the permanent a spell became as it resolved can read what was paid to cast that
spell: the mana spent on it and the alternative cost paid are the spell's records -/
theorem perm_reads_spell (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hn : spellOfPerm g g.fresh = none) :
    permSpent (moveStackObj g t .battlefield) g.fresh = (g.spent.lookup t).getD 0 ∧
    permAlt (moveStackObj g t .battlefield) g.fresh = g.altp.lookup t := by
  have hl := spellOf_resolve g t o hf hn
  have hr := move_records g t
  simp only [permSpent, permAlt, hl, hr.1, hr.2.1]; trivial

/-- THEOREM (107.3m): an enters ability of the permanent a spell became refers to the X chosen for that
spell: it reads the spell's X through the zone-event link -/
theorem etb_x_of_spell (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hn : spellOfPerm g g.fresh = none) :
    permX (moveStackObj g t .battlefield) g.fresh = xOf g t := by
  have hl := spellOf_resolve g t o hf hn
  simp only [permX, hl, xOf, (move_records g t).2.2]

/-- THEOREM (107.3c): a spell whose X is defined by its text (no {X} in its cost: Rules.xs = 0) gives its
controller no choice of X: a cast input naming any X other than 0 does nothing -/
theorem text_x_no_choice (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hx : (resolutionCastRules (ckR R o) s.cc.c.ps.s.g
      (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name).xs o.p.name = 0) (hx0 : x ≠ 0) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s :=
  castC_illegal R ctr cpy dest tgt legal X a s i md x tg o hd hf (by simp [choiceOK, hx, hx0])

end CR.CovSweep_Cast

namespace CR.CovSweep_Cast
open CR CR.Gm CR.GameValid CR.GameValidAll CR.KwAddPaid

/-- THEOREM (702.175b): two instances of offspring are two entries of the card's additional costs (indices
j1, j2); the cast records exactly the instances paid, so with only j1 paid the record answers "paid" for j1
and "not paid" for j2: each instance triggers on its own payment only -/
theorem offspring_separate (g : Game) (j1 j2 : Nat) (h : j1 ≠ j2) :
    (addPaid (adMark [j1] g) g.fresh).contains j1 = true ∧ (addPaid (adMark [j1] g) g.fresh).contains j2 = false := by
  rw [add_mark]; simp [Ne.symm h]

end CR.CovSweep_Cast

namespace CR.CovSweep_Cast
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (202.1b with 305.9): a land card has no mana cost, an unpayable cost for casting: a cast input
for a land card (whatever mode, X, targets) does nothing -/
theorem land_not_cast (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hl : (ckR R o).isLand o.p.name = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s :=
  castC_illegal R ctr cpy dest tgt legal X a s i md x tg o hd hf (by simp [choiceOK, resolutionCastRules, hl])

end CR.CovSweep_Cast

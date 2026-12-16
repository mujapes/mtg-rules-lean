import CR.CmdDmgR108
import CR.DmgLoop
import CR.NonpermBf
import CR.KwR98g
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R111 hub trust batch, harvested on the real machine (no new combinator)

Hub (R111):
* `DmgLoop.primD` (the loop's damage primitive, used by `damageStepR`/`primRD`): infect damage to a
  player now also goes through the commander-damage record `cdmPls` (903.10a counts combat damage
  dealt by a commander whatever its result; R108 had routed infect past it).
* `EffI.run` `.move`/`.first` select with `nbfx` = 400.4a plus `fixd`: a nontraditional card in the
  command zone (400.4b, 311.2, 312.2, 313.2, 314.2, 315.3) or a token already in a graveyard, exile
  or the command zone (111.8) is never picked: it stays.
-/
namespace CR.HubR111
open CR CR.Gm CR.GameValid CR.NonpermBf CR.CmdDmgR108

/-- THEOREM (903.10a + 702.90b, 704.6c): combat damage from a commander with infect (no lifelink)
to a live player adds n to that commander's total, on the loop's own damage primitive -/
theorem infect_cmd_recorded (sp : SB.Perm) (src : Nat) (g : Game) (pl n k : Nat) (o : GO) (p : SB.Pl)
    (hi : sp.has Flag.infect = true) (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0)
    (hv : liveP g pl = true) (hp : g.pls[pl]? = some p)
    (ho : g.objs.find? (·.p.id == src) = some o) (ht : o.token = false) (hc : o.copy = false) (hk : o.cmdr = some k) :
    ((primD sp src g (.dmgPl pl n true)).pls[pl]?).map (fun q => total q.cdm k) = some (total p.cdm k + n) := by
  have hkey : cmdKey g src = some k := by simp [cmdKey, ho, ht, hc, hk]
  simp only [SB.Perm.has] at hi hl
  simp only [primD, hn, hv, false_or, Bool.not_true, Bool.false_eq_true, ite_false, SB.Perm.has, hi, hl, ite_true]
  have record :
      ((infectDamagePlayer src g pl n true).pls[pl]?).map (fun q => total q.cdm k) =
        some (total p.cdm k + n) := by
    unfold infectDamagePlayer; split <;>
      simp [infectDamageWithoutPoison, cdmPls, hkey, hp, total_add]
  unfold toxG; split
  · dsimp only
    split
    · unfold ReplGame.wbG; split <;> exact record
    · simpa [List.getElem?_modify] using record
  · exact record

/-- THEOREM (903.10a): ... and the poison is still given (702.90b): both results of the one event -/
theorem infect_cmd_poison (sp : SB.Perm) (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool)
    (hi : sp.has Flag.infect = true) (hl : sp.has Flag.lifelink = false) (hn : n ≠ 0)
    (ht : toxOf sp = 0) (hv : liveP g pl = true)
    (allowed : ReplGame.costProhibited g (.prim src (.poison pl n)) = false) :
    ((primD sp src g (.dmgPl pl n cmb)).pls[pl]?).map (·.poison) = (g.pls[pl]?).map (·.poison + n) :=
  (CR.KwR98g.infect_no_life_loss sp src g pl n cmb hi hl hn ht hv allowed pl).2

/-- THEOREM (400.4b, 311.2, 312.2, 313.2, 314.2, 315.3, 111.8): "move card t to zone z" changes
nothing when every object named t fails the move's zone filter -/
theorem move_fixed (g : Game) (t : Nat) (z : Zone) (h : ∀ o ∈ g.objs, o.p.id = t → canMoveCardIn g z o = false) :
    (EffI.move t z).run g = g := by
  simp only [EffI.run]; split
  · rfl
  · rw [NonpermBf.moveFirst_none]
    · unfold entZ; simp [StickerClock.renewMoved]
    intro o ho
    by_cases e : o.p.id = t
    · simp [h o ho e]
    · simp [e]

/-- THEOREM (same rules): "put the first object with q into zone z" changes nothing when every
object with q is fixed -/
theorem first_fixed (g : Game) (q : GO → Bool) (z : Zone) (h : ∀ o ∈ g.objs, q o = true → fixd o = true) :
    (EffI.first q z).run g = g := by
  simp only [EffI.run]; split
  · rfl
  · rw [NonpermBf.moveFirst_none]
    · unfold entZ; simp
    intro o ho
    cases hq : q o
    · simp [hq]
    · simp [nbfx, h o ho hq]

/-- THEOREM (400.4b, 311.2-315.3): a plane, phenomenon, scheme, vanguard or conspiracy card in the
command zone is fixed -/
theorem nontrad_fixed (o : GO) (hz : o.zone = .command) (hn : o.p.nontrad = true) : fixd o = true := by
  simp [fixd, hz, hn]

/-- THEOREM (111.8): a token in a graveyard, exile or the command zone is fixed -/
theorem token_fixed (o : GO) (ht : o.token = true) (hz : o.zone = .graveyard ∨ o.zone = .exile ∨ o.zone = .command) :
    fixd o = true := by
  rcases hz with hz | hz | hz <;> simp [fixd, hz, ht]

/-- 400.4b: an effect cannot move a nontraditional card out of the command zone. -/
theorem nontrad_stays (g : Game) (t : Nat) (z : Zone) (other : z ≠ .command)
    (h : ∀ o ∈ g.objs, o.p.id = t → o.zone = .command ∧ o.p.nontrad = true) :
    (EffI.move t z).run g = g :=
  move_fixed g t z (fun o ho e => by
    simp [canMoveCardIn, canMoveCard_other z o other, nbfx, nontrad_fixed o (h o ho e).1 (h o ho e).2])

/-- THEOREM (111.8): a token that has left the battlefield (to a graveyard, exile or the command
zone) is not moved back by an effect before the SBA removes it -/
theorem token_stays (g : Game) (t : Nat) (z : Zone)
    (h : ∀ o ∈ g.objs, o.p.id = t → o.token = true ∧ (o.zone = .graveyard ∨ o.zone = .exile ∨ o.zone = .command)) :
    (EffI.move t z).run g = g :=
  move_fixed g t z (fun o ho e => by
    simp [canMoveCardIn, canMoveCard, nbfx, token_fixed o (h o ho e).1 (h o ho e).2, (h o ho e).1])

/-- THEOREM (111.8 on "return the first ... from your graveyard"): tokens in the graveyard are never
the object picked -/
theorem first_skips_tokens (g : Game) (q : GO → Bool) (z : Zone)
    (h : ∀ o ∈ g.objs, q o = true → o.token = true ∧ o.zone = .graveyard) :
    (EffI.first q z).run g = g :=
  first_fixed g q z (fun o ho e => token_fixed o (h o ho e).1 (.inl (h o ho e).2))

/-- THEOREM (800.4b): an effect giving control of an object to a player who has left the game does
nothing (no control change, no layer-2 record) -/
theorem control_left (g : Game) (t pl : Nat) (h : liveP g pl = false) : (EffI.control t pl).run g = g := by
  simp [EffI.run, h]

/-- THEOREM (800.4b): "... under pl's control" (a token created, or an object put onto the battlefield)
for a player who has left the game: nothing happens at all; the object stays where it is -/
theorem under_left (e : EffI) (g : Game) (pl : Nat) (h : liveP g pl = false) : (EffI.under e pl).run g = g := by
  simp [EffI.run, h]

/-- THEOREM (800.4b, the default case unchanged): for a player still in the game it is the old effect -/
theorem under_live (e : EffI) (g : Game) (pl : Nat) (h : liveP g pl = true) :
    (EffI.under e pl).run g = onObj (e.run g) g.fresh (fun x => { x with p := gainCtl x.p pl }) := by
  simp [EffI.run, h]

end CR.HubR111

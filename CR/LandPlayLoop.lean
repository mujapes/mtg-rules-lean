import CR.GameValidAllP4
/-!
# 305.2b, 305.3, 305.4 on the loop's land input (R34)

The loop plays a land through `FIn.land i` (fcstep): accepted only when mayLandF holds (main phase,
the active player holds priority with an empty stack, fewer lands played this turn (`Game.tlands`) than
landsAllowed, a land card in the active player's hand). Otherwise the input is ignored (305.2b, 305.3:
"ignore any part of an effect that instructs a player to do so" = no change at all).

* 305.2b: at or over the number of lands the player can play, the land input changes nothing
* 305.3: a land is played only by the active player, from their own hand
* 305.4: lands put onto the battlefield by spells and abilities (the board operation putOnto behind
  EffI.putOnto) are not lands played: the count of lands played (Game.tlands) is unchanged
* 305.2: an accepted land play counts exactly one land played
-/
namespace CR.LandPlayLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- THEOREM (305.2b): with as many lands played this turn as allowed, the land input changes nothing -/
theorem no_more_lands (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hn : landsAllowed R s.cc.c.ps.s.g s.pos.active ≤ s.cc.c.ps.s.g.tlands) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  have hm : mayLandF R s i = false := by
    simp only [mayLandF, Bool.and_eq_false_iff]; left; right
    exact decide_eq_false (by omega)
  simp [fcstep, hd, hm]

/-- THEOREM (305.3): unless the active player holds priority, the land input changes nothing -/
theorem only_active (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false) (hh : s.cc.c.ps.holder ≠ s.pos.active) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  have hm : mayLandF R s i = false := by
    simp only [mayLandF, Bool.and_eq_false_iff]; left; left; left; right; simpa using hh
  simp [fcstep, hd, hm]

/-- THEOREM (305.3): an accepted land play takes a land card from the active player's hand -/
theorem from_active_hand (s : FC) (i : Nat) (h : mayLandF R s i = true) :
    ∃ o, findHand s.cc.c.ps.s.g s.pos.active i = some o ∧ R.isLand o.p.name = true := by
  simp only [mayLandF, Bool.and_eq_true] at h
  revert h; cases findHand s.cc.c.ps.s.g s.pos.active i with
  | none => simp
  | some o => intro h; exact ⟨o, rfl, by simpa using h.2⟩

/-- THEOREM (305.2): an accepted land play counts exactly one more land played this turn: the step
is the land move landC followed by the SBA/trigger check, and landC adds exactly one to the turn's
count (`Game.tlands`, the counter mayLandF reads; R94: FC keeps no second counter) -/
theorem counts_one (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false) (h : mayLandF R s i = true)
    (hmv : ReplGame.moveOK s.cc.c.ps.s.g i .hand .battlefield = true) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) =
      { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := landC R s.cc.c s.pos.active i } } ∧
    (landC R s.cc.c s.pos.active i).ps.s.g.tlands = s.cc.c.ps.s.g.tlands + 1 := by
  refine ⟨by simp [fcstep, hd, h, hmv], ?_⟩
  obtain ⟨o, hf, hl⟩ := from_active_hand R s i h
  simp only [landC, hf, hl, ite_true]; split <;> rfl

/-- 305.4 helpers: the board operations behind EffI.putOnto leave the count alone -/
theorem mvBf_tlands' (g : Game) (t : Nat) : (mvBf g t).tlands = g.tlands := by
  have h0 : (mvBf0 g t).tlands = g.tlands := by
    unfold mvBf0 moveFirst; split <;> rfl
  unfold mvBf; split
  · exact h0
  · exact h0

theorem attachG_tlands' (g : Game) (a t : Nat) : (attachG g a t).tlands = g.tlands := by
  rcases attachG_cases g a t with e | e <;> rw [e]; rfl

/-- THEOREM (305.4): putting a land onto the battlefield by an effect (the board operation
behind EffI.putOnto) is not playing a land: the count of lands played this turn does not move -/
theorem put_not_played (g : Game) (t h : Nat) : (putOnto g t h).tlands = g.tlands := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact mvBf_tlands' g t
  · rw [attachG_tlands']; exact mvBf_tlands' g t


/-- THEOREM (305.2): with no effect increasing it, a player can play exactly one land each turn -/
theorem one_land_default (g : Game) (pl : Nat) (h1 : R.extraP pl = 0) (h2 : ∀ nm, R.extraLands nm = 0) :
    landsAllowed R g pl = 1 := by
  simp only [landsAllowed, h1, h2]
  induction (g.objs.filter fun o => onBf o && o.p.ctrl == pl) with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- THEOREM (305.2): continuous effects may only increase the number of lands a player can play -/
theorem at_least_one (g : Game) (pl : Nat) : 1 ≤ landsAllowed R g pl := by
  unfold landsAllowed; omega

end CR.LandPlayLoop

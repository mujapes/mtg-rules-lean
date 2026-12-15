import CR.GameValidAll
import CR.ExtStore
/-!
# 116.2c/116.2d special actions that end or ignore an effect (R32) — a LEAF on FIn.sa / Rules.sa

116.2c: some effects let a player take an action later to end a continuous effect or stop a delayed
triggered ability; 116.2d: some static abilities let a player take an action to ignore the effect for
a duration. Both are special actions: any time the player has priority (116.2c "unless the effect
says otherwise"). Taken through the generic special action of the loop (`FIn.sa pl k` with
`Rules.sa k = endAct key`): no stack, the player keeps priority (116.3), and the action is recorded
in the extension store (Game.ext tag 3, rows [player, effect key, turn tag]); the effect that
offers it reads the record (`taken`). No existing module changes; every loop invariant holds for it
by the once-for-all proof of FIn.sa.

* sa_step: the loop's input FIn.sa is exactly the guarded special action
* sa_needs_priority (116.2c): a player without priority can't take it
* sa_not_offered: an action the effect does not offer now is refused
* endAct_records: taking it records it (taken holds after)
* endAct_objs: it changes no object (an action to end/ignore an effect, nothing else)
-/
namespace CR.SpecialLater
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Ext

def slTag : Nat := 3

/-- the record "pl took the action for effect key" -/
def taken (g : Game) (pl key : Nat) : Bool := (get g slTag).any fun r => r.take 2 == [(pl : Int), (key : Int)]

/-- 116.2c/d: the special action for effect `key`, offered while `offered` says so (card data / the effect) -/
def endAct (key : Nat) (offered : TurnPos → Game → Nat → Bool) : SAct where
  ok := offered
  e := fun pl g => (put g slTag [(pl : Int), (key : Int), (g.cleanups : Int)]).ext

theorem endAct_records (key : Nat) (offered) (pl : Nat) (g : Game) : taken ((endAct key offered).run pl g) pl key = true := by
  simp only [taken, SAct.run, endAct, Ext.get, Ext.put, ite_true, List.any_append]
  simp

theorem endAct_objs (key : Nat) (offered) (pl : Nat) (g : Game) : ((endAct key offered).run pl g).objs = g.objs := by
  simp [SAct.run, endAct]

/-- the loop's result of the generic special action -/
def saRes (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt)
    (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) (pl k : Nat) : FC :=
  if specialActionReady (R.sa k) s.pos s.cc.c pl then
    { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc
                     { s.cc with c := specialActionApply (R.sa k) s.pos s.cc.c pl } }
  else s

theorem sa_step (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (hd : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.sa pl k) = saRes R ctr cpy dest tgt legal X s pl k := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]; rfl

/-- THEOREM (116.2c): a player without priority can't take the action -/
theorem sa_needs_priority (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hp : seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl = false) : fcstep R ctr cpy dest tgt legal X a s (.sa pl k) = s := by
  rw [sa_step R ctr cpy dest tgt legal X a s pl k hd]; unfold saRes
  have : (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl) = false := by simpa using hp
  simp [specialActionReady, this]

/-- THEOREM: an action not offered now is refused -/
theorem sa_not_offered (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (ho : (R.sa k).ok s.pos s.cc.c.ps.s.g pl = false) : fcstep R ctr cpy dest tgt legal X a s (.sa pl k) = s := by
  rw [sa_step R ctr cpy dest tgt legal X a s pl k hd]; unfold saRes; simp [specialActionReady, ho]

/-- 116.2e: a card such as Circling Vultures can allow its owner to
discard it as a special action whenever that player has priority. -/
def discardThisCard (permitsDiscard : Nat → Bool) (id : Nat) : SAct where
  ok := fun _ g pl => (findHand g pl id).any (fun card => permitsDiscard card.p.name)
  discardCard := fun _ _ => some id

theorem discardThisCard_ready (permitsDiscard : Nat → Bool) (id player : Nat) (pos : TurnPos) (c : CS) :
    specialActionReady (discardThisCard permitsDiscard id) pos c player = true ↔
      seatAllowed c.ps.s.g c.ps.holder player = true ∧
      ((findHand c.ps.s.g player id).any fun card => permitsDiscard card.p.name) = true := by
  simp [specialActionReady, discardThisCard]

theorem discardThisCard_taken (R ctr cpy dest tgt legal X active) (s : FC) (player key id : Nat)
    (permitsDiscard : Nat → Bool) (hr : R.sa key = discardThisCard permitsDiscard id)
    (hd : s.cc.c.ps.stepDone = false)
    (hok : specialActionReady (discardThisCard permitsDiscard id) s.pos s.cc.c player = true) :
    fcstep R ctr cpy dest tgt legal X active s (.sa player key) =
      { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc
                     { s.cc with c := setGame (specialDiscardG s.cc.c.ps.s.g player id) s.cc.c } } := by
  rw [sa_step R ctr cpy dest tgt legal X active s player key hd]
  unfold saRes
  rw [hr, if_pos hok]
  congr
  simp [specialActionApply, addSpecialActionDelays, specialActionMove, specialActionBase, specialActionAt, specialActionPaid, setGame,
    SAct.run, discardThisCard]

end CR.SpecialLater

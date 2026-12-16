import CR.GameValidStackP3
import CR.LookBackAll
/-!
# 701.6 countering and 608.3f copies on the loop's stack (R24 hub 2)

R24 hub edits in GameValidStackP3:
* `counterWG` (the loop's "counter target spell", used by ward and by `effC`) now emits
  `Event.countered t` after the card's zone event when a spell t was on the stack (603.10e emitter)
* `moveStackObj` (a spell object leaving the stack, resolution and countering) marks a copy that
  goes to the battlefield as a token (608.3f; GAPS 321)
Facts over all window states:
* 701.6a  the countered spell's card goes to the graveyard with its zone event, then `countered`
          (counter_evs); nothing on the stack: no `countered` event (counter_none_evs)
* 603.10e triggers on it look back (counter_fires_pre)
* 701.6b  no refund: countering is a WG operation, the mana pools (CS) are not touched
          (counter_no_refund)
* 608.3f  a copy leaving the stack for the battlefield is a token (copy_becomes_token); a card
          stays a non-token (card_stays_card)
-/
namespace CR.CounterLoop
open CR CR.Gm CR.GameValidStack

theorem counter_evs (s : WG) (t : Nat) (hc : stackRestricted s.g t 0 = false) (h : s.g.objs.any (fun o => o.p.id == t && o.zone == .stack) = true) :
    (counterWG s t).g.evs = (leaveStack s t .graveyard).g.evs ++ [.countered t] := by
  simp [counterWG, h, hc]

theorem counter_emits (s : WG) (t : Nat) (hc : stackRestricted s.g t 0 = false) (h : s.g.objs.any (fun o => o.p.id == t && o.zone == .stack) = true) :
    Event.countered t ∈ (counterWG s t).g.evs := by
  rw [counter_evs s t hc h]; simp

theorem counter_none_evs (s : WG) (t : Nat) (h : s.g.objs.any (fun o => o.p.id == t && o.zone == .stack) = false) :
    counterWG s t = leaveStack s t .graveyard := by
  have hc : stackRestricted s.g t 0 = false := by
    apply List.any_eq_false.mpr
    intro o ho
    have absent := List.any_eq_false.mp h o ho
    simp [absent]
  simp [counterWG, h, hc]

/-- 701.6a: the card goes to the graveyard first, with its own zone event -/
theorem counter_card_event (s : WG) (t : Nat) (o : GO)
    (hc : stackRestricted s.g t 0 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hx : (s.g.ext 11).any (· == [Int.ofNat t]) = false)
    (hr : ∀ r ∈ ReplGame.rows s.g, r.applies (.move t .stack .graveyard {}) = false) :
    (counterWG s t).g.evs = s.g.evs ++ [.zone t s.g.fresh .stack .graveyard, .countered t] := by
  have h : s.g.objs.any (fun o => o.p.id == t && o.zone == .stack) = true :=
    List.any_eq_true.2 ⟨o, List.mem_of_find?_eq_some hf, (List.find?_some hf :)⟩
  rw [counter_evs s t hc h, leaveStack_norow s t .graveyard (by rw [exZ_plain _ _ _ hx]; exact hr)]
  simp [leaveRaw, exZ_plain _ _ _ hx, moveStackObj, hf, stackMoveEvents]

/-- 603.10e: a "whenever a spell is countered" trigger looks back -/
theorem counter_fires_pre (abil : GO → List GPat) (pre post : Game) (t : Nat) :
    fires abil pre post (.countered t) = fires abil pre pre (.countered t) :=
  LookBack.fires_back abil pre post _ rfl rfl

/-- 701.6b: no refund: whatever a CS-level counter does to the window, the pools stay -/
def counterCS (c : CS) (t : Nat) : CS := { c with ps := { c.ps with s := counterWG c.ps.s t } }

theorem counter_no_refund (c : CS) (t : Nat) : (counterCS c t).pools = c.pools ∧ (counterCS c t).snow = c.snow :=
  ⟨rfl, rfl⟩

/-- the object a spell becomes when it leaves the stack for zone z -/
theorem moveStack_obj (g : Game) (t : Nat) (z : Zone) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    { o with zone := z, token := o.token || (o.copy && z == .battlefield),
             p := entCopyZ g o z (entS g o z (entO g o z ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o z, ts := g.fresh }).reborn)) } ∈ (moveStackObj g t z).objs := by   -- W1c: entry controller (616.1b)
  unfold moveStackObj; rw [hf]; exact List.mem_append_right _ (List.mem_singleton_self _)

/-- 608.3f: a copy of a permanent spell that resolves becomes a token -/
theorem copy_becomes_token (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hc : o.copy = true) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.token = true ∧ x.zone = .battlefield ∧ x.p.id = g.fresh := by
  refine ⟨_, moveStack_obj g t .battlefield o hf, ?_, rfl, ?_⟩
  · simp [hc]
  · simp [entS_id, entO_id, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

/-- a card (not a copy, not a token) stays a non-token wherever it goes -/
theorem card_stays_card (g : Game) (t : Nat) (z : Zone) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hc : o.copy = false) (ht : o.token = false) :
    ∃ x ∈ (moveStackObj g t z).objs, x.token = false ∧ x.p.id = g.fresh := by
  refine ⟨_, moveStack_obj g t z o hf, by simp [hc, ht], ?_⟩
  simp [entS_id, entO_id, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

end CR.CounterLoop

import CR.GameValidP3
import CR.ActEv
/-!
# 701.66 earthbend on the loop's effects (R24)

701.66a "Earthbend N": target land you control becomes a 0/0 land creature with haste in addition
to its other types; put N +1/+1 counters on it; when that land dies or is put into exile, return it
to the battlefield tapped under your control. As one loop effect `earthbendCore src ctl k t n ts`:
1. layer 4 + 7b (`EffI.typeC`, not "set": in addition, 205.1b): land and creature types added,
   base P/T 0/0 (Game.teffs, Game.pteffs), no end (611.2a: no stated duration)
2. layer 6 (`EffI.book` on Game.kweffs): haste, timestamp ts
3. N plus-one counters (`Prim.plus`, 122.1)
4. a delayed triggered ability (603.7a, `EffI.delay`): source src's k-th triggered ability, controlled
   by ctl, once (603.7b), on a zone event of t from the battlefield to a graveyard or exile; its
   effect (return tapped under ctl's control) is that ability's data.
701.66b "whenever a player earthbends" = when the delayed trigger is created: earth_delay.
-/
namespace CR.KwEarthbend
open CR CR.Gm CR.GameValid

/-- 701.66a: land and creature type bits -/
def landCre : Nat := 2 ^ SB.CT.land ||| 2 ^ SB.CT.creature

/-- 701.66a: the delayed trigger's event: t dies or is put into exile -/
def diesOrExiled (t : Nat) : Event → Bool
  | .zone o _ .battlefield z => o == t && (z == .graveyard || z == .exile)
  | _ => false

/-- 702.10: haste as a layer-6 entry on t -/
def hasteKE (t ts : Nat) : KE := ⟨t, ⟨.ability, ts, 0, 0, fun x => x ||| 2 ^ SB.Flag.haste⟩, .game, 0, fun l => l⟩

def hasteE (t ts : Nat) : EffI :=
  .book (fun g => { g with kweffs := g.kweffs ++ [hasteKE t ts] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

def earthbendCore (src ctl k t n ts : Nat) : EffI :=
  .seq (.typeC t false landCre true [] false (some (0, 0)))
    (.seq (hasteE t ts) (.seq (.prims src [.plus t n]) (.delay src ctl k ⟨.once, none⟩ (diesOrExiled t))))

/-- the four parts, in order (608.2c) -/
theorem earth_run (src ctl k t n ts : Nat) (g : Game) :
    (earthbendCore src ctl k t n ts).run g =
      (EffI.delay src ctl k ⟨.once, none⟩ (diesOrExiled t)).run
        (runPrims src ((hasteE t ts).run ((EffI.typeC t false landCre true [] false (some (0, 0))).run g)) [.plus t n]) := rfl

/-- effect primitives touch no effect list or delayed trigger (only objects, players, events) -/
theorem runPrims_lists (src : Nat) (ps : List Prim) : ∀ g : Game, (runPrims src g ps).teffs = g.teffs ∧
    (runPrims src g ps).pteffs = g.pteffs ∧ (runPrims src g ps).kweffs = g.kweffs ∧ (runPrims src g ps).dnew = g.dnew := by
  induction ps with
  | nil => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons q qs ih =>
    intro g; simp only [runPrims, List.foldl_cons] at ih ⊢
    have h := ih (prim src g q)
    have h2 : (prim src g q).teffs = g.teffs ∧ (prim src g q).pteffs = g.pteffs ∧ (prim src g q).kweffs = g.kweffs ∧ (prim src g q).dnew = g.dnew := by
      cases q <;> simp only [prim] <;> (try split) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
    exact ⟨h.1.trans h2.1, h.2.1.trans h2.2.1, h.2.2.1.trans h2.2.2.1, h.2.2.2.trans h2.2.2.2⟩

/-- 701.66a layer 4: one "in addition" type effect on t adding land and creature (no end) -/
theorem earth_types (src ctl k t n ts : Nat) (g : Game) (active : phasedEffectTarget g t = false) :
    ((earthbendCore src ctl k t n ts).run g).teffs = g.teffs ++ [(t, false, landCre, true, [], false, fun _ => false)] := by
  rw [earth_run]; simp only [EffI.run, hasteE]
  rw [(runPrims_lists src _ _).1]
  simp [active]
/-- 701.66a layer 7b: base P/T 0/0 on t (counters then apply in 7c) -/
theorem earth_pt (src ctl k t n ts : Nat) (g : Game) (active : phasedEffectTarget g t = false) :
    ((earthbendCore src ctl k t n ts).run g).pteffs = g.pteffs ++ [(t, 0, 0, false)] := by
  rw [earth_run]; simp only [EffI.run, hasteE]
  rw [(runPrims_lists src _ _).2.1]; simp [active]

/-- 701.66a layer 6: t has haste from now on -/
theorem earth_haste (src ctl k t n ts : Nat) (g : Game) :
    ((earthbendCore src ctl k t n ts).run g).kweffs = g.kweffs ++ [hasteKE t ts] := by
  rw [earth_run]; simp only [EffI.run, hasteE]
  rw [(runPrims_lists src _ _).2.2.1]

/-- 701.66a/b: exactly one delayed trigger is created, controlled by ctl, once, watching t -/
theorem earth_delay (src ctl k t n ts : Nat) (g : Game) :
    ∃ d, ((earthbendCore src ctl k t n ts).run g).dnew = g.dnew ++ [d] ∧ d.ctrl = ctl ∧ d.src = src ∧ d.k = k ∧
      d.dur = .once ∧ d.pat = diesOrExiled t := by
  rw [earth_run]; simp only [EffI.run, hasteE]
  exact ⟨_, by rw [(runPrims_lists src _ _).2.2.2], rfl, rfl, rfl, rfl, rfl⟩

/-- 701.66a: the delayed trigger fires on t dying or being exiled, and on nothing else of t -/
theorem dies_fires (t n : Nat) : diesOrExiled t (.zone t n .battlefield .graveyard) = true ∧
    diesOrExiled t (.zone t n .battlefield .exile) = true ∧ diesOrExiled t (.zone t n .battlefield .hand) = false := by
  simp [diesOrExiled]

/-- another object's death does not fire it -/
theorem other_no_fire (t o n : Nat) (z : Zone) (h : o ≠ t) : diesOrExiled t (.zone o n .battlefield z) = false := by
  simp [diesOrExiled, h]

/-- N plus-one counters: the counter part is exactly Prim.plus (0 = nothing, 608.2b gone = nothing) -/
theorem earth_zero_counters (src : Nat) (g : Game) (t : Nat) : runPrims src g [.plus t 0] = g := by
  simp [runPrims, prim]

/-- W3 (701.66a/b): earthbending = the process above, then the earthbend event [18, controller, 1]
(ActEv) as the delayed triggered ability has been created -/
def earthbendE (src ctl k t n ts : Nat) : EffI := .seq (earthbendCore src ctl k t n ts) (ActEv.actEv 18 ctl 1)

/-- THEOREM (701.66b): an ability that triggers whenever a player earthbends sees exactly one earthbend
event, logged right after the delayed triggered ability is created; the rest of the game is the process's -/
theorem earth_event (src ctl k t n ts : Nat) (g : Game) :
    ((earthbendE src ctl k t n ts).run g).evs = ((earthbendCore src ctl k t n ts).run g).evs ++ [.ext ActEv.evTag [18, (ctl : Int), 1]] ∧
    ((earthbendE src ctl k t n ts).run g).dnew = ((earthbendCore src ctl k t n ts).run g).dnew := by
  refine ⟨ActEv.actEv_last 18 ctl 1 _ (by decide), ?_⟩
  show ((ActEv.actEv 18 ctl 1).run _).dnew = _
  rw [ActEv.actEv_run, if_neg (by decide)]

end CR.KwEarthbend

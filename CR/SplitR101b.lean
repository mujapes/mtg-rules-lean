import CR.Zones4
import CR.EmblemLoop
import CR.KwSacCost
import CR.SkipStep
import CR.NoBackInTime
import CR.DmgLoop
import CR.TransformLoop
import CR.Discover
import CR.ResolveInfo
import CR.LinkedLoop
import CR.EntryAll
import CR.KwIncubate
/-! # R101b: rule-specific corollaries of shared machine theorems -/
namespace CR.SplitR101b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 403.4: a permanent entering the battlefield is a new object with a fresh id -/
theorem enters_new (g : Game) (o : GO) :
    ∃ n ∈ (moveTo g o .battlefield).objs, n.zone = .battlefield ∧ n.p.id = g.fresh ∧
      (moveTo g o .battlefield).fresh = g.fresh + 1 :=
  ⟨_, (Zones4.moveTo_new g o .battlefield).1, rfl, rfl, (Zones4.moveTo_new g o .battlefield).2.1⟩

/-- 406.2: exiling puts the object into the exile zone, recorded as a zone change from its zone -/
theorem exile_moves (g : Game) (o : GO) :
    (∃ n ∈ (moveTo g o .exile).objs, n.zone = .exile ∧ n.p.id = g.fresh) ∧
    (moveTo g o .exile).evs = g.evs ++ [.zone o.p.id g.fresh o.zone .exile] :=
  ⟨⟨_, (Zones4.moveTo_new g o .exile).1, rfl, rfl⟩, (Zones4.moveTo_new g o .exile).2.2⟩

/-- 408.2: an emblem is created in the command zone -/
theorem emblem_command (g : Game) (pl : Nat) :
    ∃ n ∈ ((EffI.emblem pl).run g).objs, n.zone = .command ∧ n.owner = pl :=
  let h := EmblemLoop.run_new g pl
  ⟨_, h.1, h.2.2.1, h.2.2.2.1⟩

/-- 603.6c: sacrificing a permanent logs a zone change from the battlefield (leaves-the-battlefield) -/
theorem ltb_from_battlefield (g : Game) (src : Nat) (o : GO) (hf : findBf g src = some o) :
    (∃ z, Event.zone src g.fresh .battlefield z ∈ (sacSelf g src true).evs) ∨ sacSelf g src true = g := by   -- R10: or the one step replaced the cost move by nothing (614.6)
  cases hz : g.costZ src (finZ o) with
  | none => exact .inr (by simp [sacSelf, hf, hz])
  | some z => exact .inl ⟨z, by rw [KwSacCost.sac_event_z g src o hf z hz]; simp⟩

/-- 614.1b: a skipped step happens not at all: no events are generated -/
theorem skip_no_events (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (h : skipsAt R a fs = true) :
    (advStepX R X a fs).ps.s.g.evs = fs.ps.s.g.evs := (SkipStep.skipped_nothing R X a fs h).1

/-- 615.4: prevention of a damage event cannot change events already logged -/
theorem prevent_not_back (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (t n : Nat) :
    g.evs <+: (primRD sp pick rs src g (.dmg t n)).evs := NoBackInTime.primRD_prefix sp pick rs src g _

/-- 615.6: prevented damage never happens: no event logged -/
theorem prevented_no_event (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat) (hs : shieldedAt g t = true) :
    (primD sp src g (.dmg t n)).evs = g.evs := (rd_shield_inert sp src g t n hs).2

/-- 701.28c: converting creates no new object and logs no zone change -/
theorem convert_same_object (can i) (g : Game) :
    ((TransformLoop.transformE can i).run g).fresh = g.fresh ∧
    ((TransformLoop.transformE can i).run g).evs = g.evs :=
  ⟨(TransformLoop.tr_objs can i g).2.2, (TransformLoop.tr_objs can i g).2.1⟩

/-- 701.57b: the player has discovered once the process completes -/
theorem discovered_recorded (pl h : Nat) (g : Game) :
    (pl, h) ∈ ((Discover.recDisc pl h).run g).disc := by
  rw [Discover.take_records pl 0 0 (fun _ _ => 0) [] h g]; simp

/-- 611.2d: a variable in a resolving effect is read once -/
theorem variable_once (r : Game → Nat) (k : Nat → EffI) (g : Game) :
    (EffI.look r k).run g = (k (r g)).run g := ResolveInfo.look_fixed r k g g rfl

/-- 607.4: recording into one linked pair leaves another pair's reference unchanged -/
theorem pair_separate (o : Nat) (p q : Linked.Pair) (v : Nat) (h : q ≠ p) (g : Game) :
    LinkedLoop.refsG o q ((LinkedLoop.record o p v).run g) = LinkedLoop.refsG o q g := LinkedLoop.other_pair_unseen o p q v h g

/-- 701.7a: creating a token puts it onto the battlefield -/
theorem token_on_battlefield (g : Game) (p : SB.Perm) :
    ∃ n ∈ (create g p).objs, n.zone = .battlefield ∧ n.token = true :=
  let ⟨n, hn, _, hz, ht, _⟩ := EntryAll.create_enters g p
  ⟨n, hn, hz, ht⟩

/-- 701.40e: manifesting several cards manifests the first one fully before the rest -/
theorem manifest_one_at_a_time (t : Nat) (ts : List Nat) (g : Game) :
    (KwIncubate.manyE KwIncubate.manifestE (t :: ts)).run g =
      (KwIncubate.manyE KwIncubate.manifestE ts).run ((KwIncubate.manifestE t).run g) :=
  KwIncubate.manyE_cons _ t ts g

/-- 701.58e: cloaking several cards cloaks the first one fully before the rest -/
theorem cloak_one_at_a_time (t : Nat) (ts : List Nat) (g : Game) :
    (KwIncubate.manyE KwIncubate.cloakE (t :: ts)).run g =
      (KwIncubate.manyE KwIncubate.cloakE ts).run ((KwIncubate.cloakE t).run g) :=
  KwIncubate.manyE_cons _ t ts g

end CR.SplitR101b

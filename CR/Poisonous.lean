import CR.Keywords
/-!
# 702.70 poisonous (GAPS 304)

702.70a "Poisonous N" = "Whenever this creature deals combat damage to a player, that player gets
N poison counters." The loop now reports combat damage to a player as Event.dmgPl src pl n true
(source = the dealing creature, combat flag set by toPrim), and effects can give poison counters
(Prim.poison). So poisonous is one trigger pattern plus one effect, both general.
702.70b: each instance triggers separately = one Kw.trig per instance (kwPats_replicate).
-/
namespace CR.Gm
open CR

/-- 702.70a trigger condition: o itself dealt combat damage to a player -/
def poisonPat : GPat := fun o e =>
  match e with
  | .dmgPl s _ _ cmb => s == o.p.id && cmb
  | _ => false

/-- the trigger's effect: the damaged player (from the event) gets N poison counters -/
def poisonEff (src n : Nat) : Event → Prim
  | .dmgPl _ pl _ _ => .poison pl n
  | _ => .poison 0 0

theorem poison_combat_triggers (o : GO) (pl k : Nat) : poisonPat o (.dmgPl o.p.id pl k true) = true := by
  simp [poisonPat]

/-- noncombat damage (a spell or ability, cmb = false) never triggers it -/
theorem poison_noncombat_quiet (o : GO) (s pl k : Nat) : poisonPat o (.dmgPl s pl k false) = false := by
  simp [poisonPat]

/-- another creature's damage never triggers it -/
theorem poison_other_quiet (o : GO) (s pl k : Nat) (b : Bool) (h : s ≠ o.p.id) :
    poisonPat o (.dmgPl s pl k b) = false := by
  simp [poisonPat, h]

/-- the trigger resolves to exactly N poison counters on the damaged player (122.1, 104.3d) -/
theorem poison_gives (src n s pl k : Nat) (b : Bool) (g : Game) (hl : liveP g pl = true) :
    (prim src g (poisonEff src n (.dmgPl s pl k b))).pls =
      g.pls.modify pl (fun p => { p with poison := p.poison + n }) := by
  cases n with
  | zero => rw [modify_poison_zero]; simp [poisonEff, prim]
  | succ n => simp [poisonEff, prim, hl]

/-- 702.70b: k instances of poisonous are k separate triggers -/
theorem poisonous_instances (k : Nat) : (kwPats (List.replicate k (.trig poisonPat))).length = k :=
  kwPats_replicate poisonPat k

end CR.Gm

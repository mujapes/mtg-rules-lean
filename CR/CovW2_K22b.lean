import CR.KwExileSA
import CR.KwCondAlt
import CR.KwAltPaid
import CR.CastSacCost
import CR.CovW2_K03
import CR.CovW2_K22
/-!
# W2 K22 (part 2): cost keywords on the existing cast pipeline plus the W2 timing kinds

* exiling special actions (FIn.exileSA, card data Rules.exSA) with the W2 timing kinds Rules.exSAk:
  plot (116.2k) and suspend (116.2f);
* the cost choices recorded by the cast input (FC.kicks, KwR100b) read as "kicked / bargained / gift
  promised / teamwork used / evidence collected" (linked abilities, 607);
* alternative costs whose availability is a condition on this turn's log (Rules.altOK through altGate:
  spectacle, freerunning);
* offering: an optional additional cost that lets the spell be cast as though it had flash (W2
  Rules.flashIf) and sacrifices as the cast goes through (Rules.xsac).
All quantified over every rules record, loop state and input.
-/
namespace CR.CovW2_K22b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-! ## exiling special actions: timing kinds -/

/-- the special action k of a hand card, accepted: the pool pays its cost and the card is exiled
(R31 saG), then the loop's usual check; nothing else is required than the timing kind -/
theorem sa_accepted (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool))
    (hd : s.cc.c.ps.stepDone = false) (hf : saFind R s.cc.c.ps.s.g pl i k = some oa)
    (hh : pl = s.cc.c.ps.holder) (ht : saTime R s pl oa k = true) (hp : (payS s.cc.c pl oa.2.1).isSome = true)
    (hmv : ReplGame.moveOK s.cc.c.ps.s.g i (saOrigin s.cc.c.ps.s.g i) .exile = true) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) =
      { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } } := by
  rw [KwExileSA.sa_step R ctr cpy dest tgt legal X a s pl i k hd]; unfold KwExileSA.saRes; rw [hf]
  subst hh; simp [ht, hp, hmv]

theorem sa_refused (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool))
    (hd : s.cc.c.ps.stepDone = false) (hf : saFind R s.cc.c.ps.s.g pl i k = some oa)
    (ht : saTime R s pl oa k = false) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  rw [KwExileSA.sa_step R ctr cpy dest tgt legal X a s pl i k hd]; unfold KwExileSA.saRes; rw [hf]
  simp [ht]

/-- 702.170a: plotting requires priority in the player's main phase with
an empty stack. An otherwise legal plot pays its cost and exiles the card. -/
theorem plot_timing (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool))
    (hd : s.cc.c.ps.stepDone = false) (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hk : R.exSAk oa.1.p.name k = 1) :
    (pl = s.cc.c.ps.holder → pl = s.pos.active → (s.pos.step = .main1 ∨ s.pos.step = .main2) →
      s.cc.c.ps.s.stack = [] → (payS s.cc.c pl oa.2.1).isSome = true →
      ReplGame.moveOK s.cc.c.ps.s.g i (saOrigin s.cc.c.ps.s.g i) .exile = true →
      fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) =
        { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } }) ∧
    (seatAllowed s.cc.c.ps.s.g s.pos.active pl = false → fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s) ∧
    (s.cc.c.ps.s.stack ≠ [] → fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s) ∧
    (¬ (s.pos.step = .main1 ∨ s.pos.step = .main2) →
      fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s) := by
  refine ⟨fun hh ha main he hp hmv =>
      sa_accepted R ctr cpy dest tgt legal X a s pl i k oa hd hf hh (by simp [saTime, hk, ha, main, he]) hp hmv,
    fun ha => sa_refused R ctr cpy dest tgt legal X a s pl i k oa hd hf (by simp [saTime, hk, ha]),
    fun he => sa_refused R ctr cpy dest tgt legal X a s pl i k oa hd hf ?_,
    fun main => sa_refused R ctr cpy dest tgt legal X a s pl i k oa hd hf (by simp [saTime, hk, main])⟩
  have : s.cc.c.ps.s.stack.isEmpty = false := by cases h : s.cc.c.ps.s.stack <;> simp_all
  simp [saTime, hk, this]

/-- THEOREM (702.170b): exiling a card with plot is a special action: it does not use the stack (the
board edit leaves the stack and the priority holder as they were) -/
theorem plot_no_stack (R : Rules) (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool)) :
    (setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1)).ps.s.stack = s.cc.c.ps.s.stack ∧
    (setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1)).ps.holder = s.cc.c.ps.holder :=
  ⟨rfl, rfl⟩

/-- THEOREM (116.2f): suspending is a special action a player may take any time they have priority, but
only if they could begin to cast the card: a card cast with no timing restriction (an instant, or flash)
may be suspended on any player's turn with a non-empty stack; a sorcery-timed card only in its owner's
main phase with an empty stack -/
theorem suspend_timing (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool))
    (hd : s.cc.c.ps.stepDone = false) (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hk : R.exSAk oa.1.p.name k = 2)
    (hT : R.tyTime = true) :
    (tySorc R oa.1 = false → suspendCanBegin R s pl oa.1 = true → pl = s.cc.c.ps.holder → (payS s.cc.c pl oa.2.1).isSome = true →
      ReplGame.moveOK s.cc.c.ps.s.g i (saOrigin s.cc.c.ps.s.g i) .exile = true →
      fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) =
        { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } }) ∧
    (tySorc R oa.1 = true → CR.mayCast true (decide (s.pos.step = .main1 ∨ s.pos.step = .main2)) (seatAllowed s.cc.c.ps.s.g s.pos.active pl) s.cc.c.ps.s.stack.isEmpty = false →
      fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s) := by
  refine ⟨fun hs allowed hh hp hmv => sa_accepted R ctr cpy dest tgt legal X a s pl i k oa hd hf hh (by simp [saTime, hk, hT, hs, allowed, CR.mayCast]) hp hmv,
    fun hs hm => sa_refused R ctr cpy dest tgt legal X a s pl i k oa hd hf (by simp only [saTime, hk, hT, hs, ite_true, hm, Bool.and_false])⟩

theorem suspend_refuses_prohibited_cast (R ctr cpy dest tgt legal X a) (s : FC) (pl i k : Nat)
    (oa : GO × (Cost × Cost × Bool)) (hd : s.cc.c.ps.stepDone = false)
    (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hk : R.exSAk oa.1.p.name k = 2)
    (prohibited : suspendCanBegin R s pl oa.1 = false) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s :=
  sa_refused R ctr cpy dest tgt legal X a s pl i k oa hd hf (by simp [saTime, hk, prohibited])

/-! ## recorded cost choices read by linked abilities -/

/-- SCHEMA (607.2i): a spell with an optional additional cost j and an ability referring to whether
that cost was paid: after a cast that went through, the resolving spell's effect is built from the
recorded choice, which contains j exactly when j was chosen as the spell was cast -/
theorem linked_paid (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks)
    (chs) (c : Nat × Nat × List Tgt) (hch : chs.lookup s.cc.c.ps.s.g.fresh = some c) (j : Nat) :
    effChosen R chs (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks (s.cc.c.ps.s.g.fresh, 0)
      = R.effMX (s.cc.c.ps.s.g.fresh, 0) c.1 c.2.1 adds ∧
    (((fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks.lookup s.cc.c.ps.s.g.fresh).getD []).contains j
      = adds.contains j :=
  ⟨KwR100b.kicked_linked R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne chs c hch,
   KwR100b.kicked_each R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne j⟩

/-- THEOREM (701.59c): collect evidence (additional cost j): the ability referring to whether evidence
was collected reads exactly whether j was chosen for this spell -/
theorem evidence_linked (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks)
    (chs) (c : Nat × Nat × List Tgt) (hch : chs.lookup s.cc.c.ps.s.g.fresh = some c) (j : Nat) :
    effChosen R chs (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks (s.cc.c.ps.s.g.fresh, 0)
      = R.effMX (s.cc.c.ps.s.g.fresh, 0) c.1 c.2.1 adds ∧
    (((fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks.lookup s.cc.c.ps.s.g.fresh).getD []).contains j
      = adds.contains j :=
  linked_paid R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne chs c hch j

/-- THEOREM (702.166c): the "if it was bargained" abilities read only this spell's bargain choice -/
theorem bargain_linked (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks)
    (chs) (c : Nat × Nat × List Tgt) (hch : chs.lookup s.cc.c.ps.s.g.fresh = some c) (j : Nat) :
    effChosen R chs (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks (s.cc.c.ps.s.g.fresh, 0)
      = R.effMX (s.cc.c.ps.s.g.fresh, 0) c.1 c.2.1 adds ∧
    (((fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks.lookup s.cc.c.ps.s.g.fresh).getD []).contains j
      = adds.contains j :=
  linked_paid R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne chs c hch j

/-- THEOREM (702.174k): a spell's gift was promised exactly when its controller declared paying the gift
cost (index j) as it was cast: that is the record the cast leaves for the spell -/
theorem gift_promised (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks) (j : Nat) :
    (((fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks.lookup s.cc.c.ps.s.g.fresh).getD []).contains j
      = adds.contains j :=
  KwR100b.kicked_each R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne j

/-- THEOREM (702.194b): a spell was cast "using teamwork" exactly when its caster declared paying the
teamwork cost (index j) -/
theorem teamwork_used (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hne : (fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks ≠ s.kicks) (j : Nat) :
    (((fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd)).kicks.lookup s.cc.c.ps.s.g.fresh).getD []).contains j
      = adds.contains j :=
  KwR100b.kicked_each R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf hne j

/-! ## alternative costs gated by this turn's log -/

/-- THEOREM (702.137a): spectacle (alternative cost j, gate KwAltPaid.spectacleOK as card data): if no
opponent of the caster lost life this turn, casting for the spectacle cost does nothing -/
theorem spectacle_gate (isSpec : Nat → Nat → Bool) (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) adds dv fd (o : GO) (j : Nat)
    (hR : R.altOK = KwAltPaid.spectacleOK isSpec) (hs : isSpec o.p.name j = true)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (configured : j < (R.alts o.p.name).length)
    (hn : ¬ ∃ p d, Event.lifeChg p d ∈ KwAltPaid.thisTurn s.cc.c.ps.s.g ∧ p ≠ castPl s.cc.c.ps.s.g s.cc.c.ps.holder i ∧ d < 0) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg (some j) adds dv fd) = s := by
  apply KwAltPaid.castC_alt_gate R ctr cpy dest tgt legal X a s i md x tg (some j) adds dv fd o hd hf
  rw [KwAltPaid.printed_alt_gate R _ _ j o configured]
  simp only [altGate, hR]
  cases h : KwAltPaid.spectacleOK isSpec s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name j
  · rfl
  · exact absurd ((KwAltPaid.spectacle_iff isSpec _ _ _ j hs).1 h) hn

/-- 702.173a freerunning as card data for Rules.altOK: alternative cost j of a card with freerunning is
offered when a player was dealt combat damage this turn by a source that qualified (an Assassin creature
or a commander under the caster's control) when it dealt it (`was g pl`, read from the game) -/
def freerunGate (isFree : Nat → Nat → Bool) (was : Game → Nat → Nat → Bool) (g : Game) (pl nm j : Nat) : Bool :=
  !isFree nm j || KwCondAlt.freerunOK g.evs g.tst (was g pl)

/-- THEOREM (702.173a): freerunning: unless such combat damage was dealt this turn, casting for the
freerunning cost does nothing; noncombat damage never opens it -/
theorem freerunning_gate (isFree : Nat → Nat → Bool) (was : Game → Nat → Nat → Bool) (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) adds dv fd (o : GO) (j : Nat)
    (hR : R.altOK = freerunGate isFree was) (hs : isFree o.p.name j = true)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (configured : j < (R.alts o.p.name).length)
    (hn : ¬ ∃ src pl n, Event.dmgPl src pl n true ∈ s.cc.c.ps.s.g.evs.drop s.cc.c.ps.s.g.tst ∧
        was s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) src = true ∧ 0 < n) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg (some j) adds dv fd) = s := by
  apply KwAltPaid.castC_alt_gate R ctr cpy dest tgt legal X a s i md x tg (some j) adds dv fd o hd hf
  rw [KwAltPaid.printed_alt_gate R _ _ j o configured]
  simp only [altGate, hR, freerunGate, hs, Bool.not_true, Bool.false_or]
  cases h : KwCondAlt.freerunOK s.cc.c.ps.s.g.evs s.cc.c.ps.s.g.tst (was s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i))
  · rfl
  · exact absurd ((KwCondAlt.free_iff _ _ _).1 h) hn

/-! ## offering -/

/-- THEOREM (702.48a): offering: a spell whose offering cost (additional cost j: sacrificing a permanent of
the quality) is chosen may be cast any time its caster could cast an instant (as though it had flash):
the timing rule then imposes nothing; and the sacrifice the cast makes (702.48b, 601.2h) is of permanents
the caster controls only, made only if the cast went through -/
theorem offering (R : Rules) (c : CS) (cost : Nat → Cost) (m : Bool) (pl i : Nat) (o : GO) alt adds (j : Nat)
    (hfi : R.flashIf o.p.name = fun _ adds => adds.contains j) (hj : j ∈ adds)
    (hl : lastFor c.ps.s.g pl i = false) (hf : findCast c.ps.s.g pl i = some o) :
    Gm.cast cost (CovW2_K03.castSorc R c.ps.s.g pl i o alt adds) m c pl i = Gm.cast cost (fun _ => false) true c pl i ∧
    (∀ (c' : CS) (q : Nat), q ∈ xsList R pl c c' → ∃ y, findBf c'.ps.s.g q = some y ∧ y.p.ctrl = pl) ∧
    (∀ (c' : CS), c'.ps.s.g.fresh = c.ps.s.g.fresh → xsCast R pl c c' = c') :=
  ⟨CovW2_K03.flash_if_paid R c cost m pl i o alt adds hl (by rw [hfi]; simpa using hj) hf,
   fun c' q hq => CastSacCost.xsList_ctrl R pl c c' q hq,
   fun c' h => CastSacCost.refused_no_sac R pl c c' h⟩

end CR.CovW2_K22b

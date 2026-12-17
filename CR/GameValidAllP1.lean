import CR.GameValidStack
import CR.GameLand
import CR.DayNightPrev
import CR.Divide
import CR.Dig
import CR.Phasing
import CR.TrigMulti
import CR.StickerClock
-- part 1 of CR.GameValidAll (lines 12-281 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack


/-- the full validity statement for one state, including priority bookkeeping -/
def Valid (n : Nat) (s : CC) : Prop := AllValid s ∧ PrioOK n s.c

theorem cplay_prio (R ctr cpy dest tgt legal X) : ∀ (ms : List CMove) (s : CC),
    PrioOK R.table.n s.c → PrioOK R.table.n (cplay R ctr cpy dest tgt legal X ms s).c
  | [], _, h => h
  | m :: ms, s, h => cplay_prio R ctr cpy dest tgt legal X ms _ (cmove_prio R ctr cpy dest tgt legal X m s h)

/-- MAIN THEOREM, full form: from a fresh game (objects 0..n-1, empty stack, no tokens,
priority with a seated player, no passes yet), every state reached by any non-empty input
sequence satisfies every invariant, including that priority, the active player and the pass
count always name real seats. -/
theorem no_invalid_game_state_full (R ctr cpy dest tgt legal X) (ms : List CMove) (s : CC) (hms : ms ≠ [])
    (hid : s.c.ps.s.g.objs.map (·.p.id) = List.range s.c.ps.s.g.objs.length)
    (hf : s.c.ps.s.g.fresh = s.c.ps.s.g.objs.length) (hst : s.c.ps.s.stack = []) (hp : s.c.ps.s.pend = [])
    (ht : ∀ o ∈ s.c.ps.s.g.objs, o.token = false) (hz : ∀ o ∈ s.c.ps.s.g.objs, o.zone ≠ .stack)
    (hn : ∀ o ∈ s.c.ps.s.g.objs, o.zone ≠ .outside) (hpr : PrioOK R.table.n s.c) :
    Valid R.table.n (cplay R ctr cpy dest tgt legal X ms s) :=
  ⟨no_invalid_game_state R ctr cpy dest tgt legal X ms s hms hid hf hst hp ht hz hn,
   cplay_prio R ctr cpy dest tgt legal X ms s hpr⟩

/-! ## the real turn flow (GameFlow.move) is a special case -/

theorem firstTo_tok (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO) (r : List GO × Event), firstTo q z f l = some r →
      ∀ o ∈ r.1, o ∈ l ∨ ∃ x ∈ l, q x = true ∧ o.token = x.token
  | [], _, h, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, o, ho => by
    simp only [firstTo] at h
    split at h
    · rename_i hq; cases h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Or.inr ⟨x, List.mem_cons_self, hq, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ ho)
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Or.inl List.mem_cons_self
      · rcases firstTo_tok q z f xs r' hr' o ho with h1 | ⟨y, hy, hqy, ht⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hqy, ht⟩

theorem drawG_tokens (ap : Nat) (g : Game) (ht : TokensOnBf g) : TokensOnBf (drawG ap g) := by
  unfold drawG; split
  · exact ht
  · rename_i r hr
    rw [drawL_eq] at hr
    intro o ho hk
    rcases firstTo_tok _ _ _ _ r hr o ho with h1 | ⟨x, hx, hq, htk⟩
    · exact ht o h1 hk
    · have hl : x.zone = .library := by
        simp [isLib] at hq; exact hq.2.1
      rcases ht x hx (htk ▸ hk) with e | e <;> rw [hl] at e <;> cases e

theorem enter_ok (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (enter p c.ps.s.g) c) ∧ Valid₆ (setGame (enter p c.ps.s.g) c).ps.s := by
  unfold enter; split
  · exact ⟨editG_inv _ (untap_pure _) c h, editG_v6 _ (untap_pure _) c h6⟩
  · have f := drawC_facts {} p.active c.ps.s.g h.1
    simp only [drawC] at f
    refine ⟨⟨f.1, ⟨?_, f.2.2.2 h.2.1.2.1, h.2.1.2.2⟩, drawG_tokens _ _ h.2.2⟩,
      v6_of_back c.ps.s _ f.2.2.1 (fun x hx _ => hx) h6⟩
    intro x hx hsp
    obtain ⟨o, ho, hid, hz⟩ := h.2.1.1 x hx hsp
    obtain ⟨o', ho', hid', hz'⟩ := f.2.1 o ho hz
    exact ⟨o', ho', hid'.trans hid, hz'⟩
  · exact ⟨editG_inv _ cleanup_pure c h, editG_v6 _ cleanup_pure c h6⟩
  · exact ⟨h, h6⟩

/-! ## 502.1/702.26 the phasing event of the loop's untap step (R31, GAPS 318) -/

/-- 702.26 phasing: its keyword bit (layer 6, read through kw6; bit number new to the tree) -/
def phBit : Nat := 31

/-- 702.26a: o has phasing now (613.1f layer 6) -/
def hasPh (g : Game) (o : GO) : Bool := (kw6 g o).testBit phBit

/-- 702.26a/g/h: what phases out in ap's untap step: directly (phased in, with phasing, ap controls)
and, indirectly, what is attached to those (an object that would do both: only indirectly) -/
def phOutIds (g : Game) (ap : Nat) : List Nat :=
  let d := goingOut (hasPh g) g ap
  let ind := d.flatMap (attachedTo g)
  d.filter (fun i => !ind.contains i) ++ ind

/-- 702.26f (R33): "for as long as" effects whose condition no longer holds after the phasing event have ended
(611.2b): they are removed, so phasing back in does not revive them (layer 2 control, layer 6 keyword effects) -/
def phEnd (g : Game) : Game :=
  { g with ctleffs := g.ctleffs.filter (fun e => DDur.on g e.2.2), kweffs := g.kweffs.filter (KE.alive g) }

/-- 702.26a + 603.10b: the phasing event (Phasing.phaseEvent: simultaneous, 702.26d no zone change),
logging a phasedOut event for each permanent that phases out -/
def phStep (ap : Nat) (g : Game) : Game :=
  phEnd { phaseEvent (hasPh g) false g ap with evs := g.evs ++ (phOutIds g ap).map Event.phasedOut }

/-- Pending exert restrictions record the player who exerted the permanent
and the battlefield identity of that permanent. -/
abbrev exertTag : Nat := exertRestrictionTag

def exertActive (g : Game) (active id : Nat) : Bool :=
  (g.ext exertTag).any fun
    | [player, permanent] => 0 ≤ player && permanent == (id : Int) &&
        seatAllowed g active player.toNat
    | _ => false

def expireExert (g : Game) (active : Nat) : List (List Int) :=
  (g.ext exertTag).filter fun
    | [player, _] => !(0 ≤ player && seatAllowed g active player.toNat)
    | _ => true

/-- A row [source, permanent] permits the current controller to leave
that permanent tapped in their untap step. A negative source is an
already-resolved effect. -/
@[simp] def optionalUntapTag : Nat := 190

def untapChoiceKey (permanent : Nat) : Nat := 2 ^ 53 + permanent

def declineUntap (g : Game) (o : GO) : Bool :=
  g.picks (o.p.ctrl, untapChoiceKey o.p.id) == 1 &&
    (g.ext optionalUntapTag).any fun
      | [source, permanent] =>
        permanent == (o.p.id : Int) && (source < 0 || lsOnBf g source.toNat)
      | _ => false

/-- 702.26b: a phased-out permanent does not exist for the untap (502.3) -/
def untapIn (g : Game) (ap : Nat) (o : GO) : GO :=
  if isOut g o.p.id || (ReplGame.replG g (.tap o.p.id false)).isNone || !seatAllowed g ap o.p.ctrl then o
  else if onBf o && (exertActive g ap o.p.id || declineUntap g o) then { o with p := o.p.clrF SB.Flag.sick }
  else untapGO o.p.ctrl o

/-- 502.3 and 805.4: untap the eligible permanents of the active player
or active team after the earlier untap-step actions. -/
def untapPermanents (ap : Nat) (g : Game) : Game :=
  { g with
    objs := g.objs.map (untapIn g ap)
    ext := fun tag => if tag = exertTag then expireExert g ap else g.ext tag
    blkd := [] }

def phUntap (ap : Nat) (g : Game) : Game := untapPermanents ap (phStep ap g)

/-- the loop's turn-based action on entering a step: the untap step phases first -/
def enterP (p : TurnPos) (g : Game) : Game := if p.step = .untap then phUntap p.active g else enter p g

theorem untapIn_pure (g : Game) (ap : Nat) : Pure (untapIn g ap) := by
  intro o; unfold untapIn; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · exact untap_pure o.p.ctrl o

/-- one phasing move of an object: between the battlefield and the phased-out status only -/
theorem phz_zone (ids : List Nat) (z : Zone) (hz : z = .battlefield ∨ z = .phased) (o : GO) :
    (phz ids z o).zone = o.zone ∨ ((o.zone = .battlefield ∨ o.zone = .phased) ∧ ((phz ids z o).zone = .battlefield ∨ (phz ids z o).zone = .phased)) := by
  by_cases h : o.zone = .battlefield ∨ o.zone = .phased
  · exact .inr ⟨h, phz_bf ids o z hz h⟩
  · exact .inl (phz_other ids z o (fun e => h (.inl e)) (fun e => h (.inr e)))

/-- the phasing event's object change: phase in (to the battlefield), then phase out -/
def phF (A B : List Nat) (o : GO) : GO := phz A .phased (phz B .battlefield o)

theorem phF_zone (A B : List Nat) (o : GO) :
    (phF A B o).zone = o.zone ∨ ((o.zone = .battlefield ∨ o.zone = .phased) ∧ ((phF A B o).zone = .battlefield ∨ (phF A B o).zone = .phased)) := by
  unfold phF
  rcases phz_zone B .battlefield (.inl rfl) o with h1 | ⟨h1, h1'⟩ <;>
    rcases phz_zone A .phased (.inr rfl) (phz B .battlefield o) with h2 | ⟨h2, h2'⟩
  · exact .inl (h2.trans h1)
  · exact .inr ⟨h1 ▸ h2, h2'⟩
  · exact .inr ⟨h1, h2 ▸ h1'⟩
  · exact .inr ⟨h1, h2'⟩

theorem phStep_shape (ap : Nat) (g : Game) : ∃ A B, (phStep ap g).objs = g.objs.map (phF A B) := by
  refine ⟨goingOut (hasPh g) g ap ++ (goingOut (hasPh g) g ap).flatMap (attachedTo (phaseIn g (comingIn g ap))),
    comingIn g ap ++ (comingIn g ap).flatMap (attachedOut g), ?_⟩
  simp only [phStep, phEnd, phaseEvent, phaseOut, phaseIn, List.map_map, Bool.false_eq_true, ite_false]; rfl

theorem phStep_objs (ap : Nat) (g : Game) : (phStep ap g).objs.map (·.p) = g.objs.map (·.p) ∧ (phStep ap g).fresh = g.fresh := by
  obtain ⟨A, B, e⟩ := phStep_shape ap g
  refine ⟨by rw [e, List.map_map]; apply List.map_congr_left; intro o _; simp [phF], by simp [phStep, phEnd, phaseEvent, phaseOut, phaseIn]⟩

theorem phStep_ok (ap : Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (phStep ap c.ps.s.g) c) ∧ Valid₆ (setGame (phStep ap c.ps.s.g) c).ps.s := by
  obtain ⟨A, B, e⟩ := phStep_shape ap c.ps.s.g
  have hf := (phStep_objs ap c.ps.s.g).2
  have hid : (phStep ap c.ps.s.g).objs.map (·.p.id) = c.ps.s.g.objs.map (·.p.id) := by
    rw [e, List.map_map]; apply List.map_congr_left; intro o _; simp [phF]
  have back : ∀ o' ∈ (phStep ap c.ps.s.g).objs, ∃ o ∈ c.ps.s.g.objs, o' = phF A B o := by
    intro o' ho'; rw [e] at ho'; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'; exact ⟨o, ho, rfl⟩
  have hst : ∀ o, (phF A B o).zone = .stack → o.zone = .stack := by
    intro o hz; rcases phF_zone A B o with h1 | ⟨_, h1 | h1⟩
    · exact h1 ▸ hz
    · rw [h1] at hz; cases hz
    · rw [h1] at hz; cases hz
  obtain ⟨⟨h1, h2⟩, ⟨h4, h5, hp⟩, ht⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_, hp⟩, ?_⟩, ?_⟩
  · intro o' hm; obtain ⟨o, ho, rfl⟩ := back o' hm
    show (phF A B o).p.id < (phStep ap c.ps.s.g).fresh; rw [hf]; simpa [phF] using h1 o ho
  · show ((phStep ap c.ps.s.g).objs.map (·.p.id)).Nodup; rw [hid]; exact h2
  · intro x hx hs; obtain ⟨o, hm, hi, hz⟩ := h4 x hx hs
    refine ⟨phF A B o, by show phF A B o ∈ (phStep ap c.ps.s.g).objs; rw [e]; exact List.mem_map_of_mem hm, by simpa [phF] using hi, ?_⟩
    rcases phF_zone A B o with h1 | ⟨h1, _⟩
    · exact h1.trans hz
    · rw [hz] at h1; rcases h1 with h1 | h1 <;> cases h1
  · intro o' hm; obtain ⟨o, ho, rfl⟩ := back o' hm
    refine ⟨fun hz => by simpa [phF] using (h5 o ho).1 (hst o hz), ?_⟩
    rcases phF_zone A B o with h1 | ⟨_, h1 | h1⟩
    · rw [h1]; exact (h5 o ho).2
    · rw [h1]; simp
    · rw [h1]; simp
  · intro o' hm htk; obtain ⟨o, ho, rfl⟩ := back o' hm
    have := ht o ho (by simpa [phF] using htk)
    rcases phF_zone A B o with h1 | ⟨_, h1⟩
    · rw [h1]; exact this
    · exact h1
  · intro o' hm hz; obtain ⟨o, ho, rfl⟩ := back o' hm
    have := h6 o ho (hst o hz); simpa [phF, setGame] using this

theorem untapPermanents_ok (ap : Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (untapPermanents ap c.ps.s.g) c) ∧
      Valid₆ (setGame (untapPermanents ap c.ps.s.g) c).ps.s := by
  let edit := editG (untapIn c.ps.s.g ap) c
  have inv := editG_inv (untapIn c.ps.s.g ap) (untapIn_pure _ ap) c h
  have valid := editG_v6 (untapIn c.ps.s.g ap) (untapIn_pure _ ap) c h6
  exact ⟨setGame_inv _ edit inv rfl rfl rfl,
    v6_of_back edit.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) valid⟩

theorem phUntap_ok (ap : Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (phUntap ap c.ps.s.g) c) ∧ Valid₆ (setGame (phUntap ap c.ps.s.g) c).ps.s := by
  have phased := phStep_ok ap c h h6
  exact untapPermanents_ok ap (setGame (phStep ap c.ps.s.g) c) phased.1 phased.2

theorem enterP_ok (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (enterP p c.ps.s.g) c) ∧ Valid₆ (setGame (enterP p c.ps.s.g) c).ps.s := by
  unfold enterP; split
  · exact phUntap_ok _ c h h6
  · exact enter_ok p c h h6

def csOf (fs : FS) (pools : List Mana) : CS := { ps := fs.ps, pools := pools }

/-- THEOREM: the rules' own turn flow (500.1 step order, turn-based actions on entering a
step, priority rounds, resolution) keeps every invariant, provided activated entries are
abilities (spells only enter the stack by casting). -/
theorem flow_ok (t : CR.Table) (abil) (tbl dest tgt legal) (a : Bool) (fs : FS) (d : Option (Nat × Nat))
    (hd : ∀ x, d = some x → isSpell x = false) (pools : List Mana)
    (h : Inv (csOf fs pools)) (h6 : Valid₆ fs.ps.s) :
    Inv (csOf (CR.Gm.move t abil (effT tbl dest tgt legal) a fs d) pools) ∧
    Valid₆ (CR.Gm.move t abil (effT tbl dest tgt legal) a fs d).ps.s := by
  unfold CR.Gm.move; split
  · -- advance to the next step and perform its turn-based action
    have e := enter_ok
      (if fs.pos.step = .cleanup && fs.again then fs.pos else advance t.n a fs.pos) (csOf fs pools) h h6
    unfold advStep; dsimp only
    exact ⟨e.1, e.2⟩
  · split
    · exact ⟨gpass_T3 t abil _ (effT_T2 _ _ _ _) (csOf fs pools) h,
        gpassT_v6 t abil _ _ _ _ (csOf fs pools) h6⟩
    · rename_i x
      have hs := hd x rfl
      refine ⟨⟨h.1, ⟨?_, h.2.1.2.1, h.2.1.2.2⟩, h.2.2⟩, ?_⟩
      · intro y hy hsp
        simp only [csOf, gact, List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [hs] at hsp; cases hsp
        · exact h.2.1.1 y hy hsp
      · intro o ho hz; exact List.mem_cons_of_mem _ (h6 o ho hz)

/-! ## checked turn flow: 500.1 step order with real casting/activation (601/602/605) -/

/-- one input in the real flow: a finished step advances (with its turn-based action);
otherwise the input is a checked player move (cast, activate, mana ability, pass) -/
def fstep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (a : Bool)
    (st : FS × List Mana) (m : Move) : FS × List Mana :=
  if st.1.ps.stepDone then (advStep R.table.n a st.1, st.2)
  else
    let c := (TMove.base m).applyT R ctr cpy dest tgt legal { ps := st.1.ps, pools := st.2 }
    ({ st.1 with ps := c.ps }, c.pools)

def frun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (a : Bool)
    (ms : List Move) (st : FS × List Mana) : FS × List Mana :=
  ms.foldl (fstep R ctr cpy dest tgt legal a) st

def FOK (st : FS × List Mana) : Prop := Inv { ps := st.1.ps, pools := st.2 } ∧ Valid₆ st.1.ps.s

theorem fstep_ok (R ctr cpy dest tgt legal a) (st : FS × List Mana) (m : Move) (h : FOK st) :
    FOK (fstep R ctr cpy dest tgt legal a st m) := by
  unfold fstep; split
  · have e := enter_ok
      (if st.1.pos.step = .cleanup && st.1.again then st.1.pos else advance R.table.n a st.1.pos)
      { ps := st.1.ps, pools := st.2 } h.1 h.2
    unfold advStep; dsimp only
    exact ⟨e.1, e.2⟩
  · exact tplayT_ok R ctr cpy dest tgt legal [.base m] { ps := st.1.ps, pools := st.2 } h.1 h.2

/-- THEOREM: a whole game run by the rules' own turn flow, with real casting and activation,
never reaches an invalid state, from any valid state, for any inputs. -/
theorem frun_ok (R ctr cpy dest tgt legal a) : ∀ (ms : List Move) (st : FS × List Mana),
    FOK st → FOK (frun R ctr cpy dest tgt legal a ms st)
  | [], _, h => h
  | m :: ms, st, h => frun_ok R ctr cpy dest tgt legal a ms _ (fstep_ok R ctr cpy dest tgt legal a st m h)

/-! ## the real flow with combat at its own steps (506-511) -/

structure FC where
  pos : TurnPos
  again : Bool := false
  cc : CC
  dn : Option CR.DayNightPrev.DN := none   -- 726: day, night, or neither (none)
  casts : Nat := 0     -- 502.2: spells the active player has cast this turn
  acts : List (Nat × Nat) := []   -- 602.5b: activations this turn (object id, ability index)
  kicks : List (Nat × List Nat) := []   -- 601.2b/702.33: additional costs paid for each spell (spell id -> chosen additional costs)
  dvs : List (Nat × List Nat) := []   -- 601.2d: announced division among targets per spell id
  chs : List (Nat × (Nat × Nat × List Tgt)) := []   -- 601.2b-c: choices made for each spell cast with them (spell id -> mode, X, targets)
  turnNo : Nat := 1   -- 103.8: turns begun so far (the game starts in turn 1)

inductive FIn where
  | m (mv : Move) (tg : Option (List Tgt) := none)   -- 602.2b->601.2c: an activation's chosen targets (none = the default choice tgt)
  | attack (as : List (Nat × ATgt))   -- (attacker, player/planeswalker/battle it attacks)
  | block (B : List (Nat × Nat))
  | fight (asg : List (Nat × Tgt × Nat))
  | land (i : Nat)   -- 305.1: the active player plays land card i
  | band (bs : List (List Nat))   -- 702.22c: bands among the attackers just declared
  | discard (ids : List Nat)   -- 514.1: the active player discards these hand cards down to maximum hand size
  | concede (pl : Nat)   -- 104.3a: a player concedes (accepted whenever the loop waits for a player input; an input during a step with no priority only advances the step)
  | order (pl : Nat) (rk : List ((Nat × Nat) × Nat)) (tc : List (Nat × List Tgt) := []) (ch : List (Nat × Nat) := [])   -- 603.3b: pl ranks their own triggered abilities (source id, ability) for the next time several wait at once; 603.3d: and chooses targets for their triggers by log index
  | castC (i md x : Nat) (tg : List Tgt) (alt : Option Nat := none) (adds : List Nat := []) (dv : List Nat := []) (fd : Bool := false)   -- 708.4 (R27): fd = cast face down; 601.2: the priority holder casts hand card i (608.2g: or the player an effect lets cast object i now, Game.fcast) choosing mode md, X = x, targets tg, an alternative cost, additional costs and (601.2d) the division among targets
  | protect (who b pl : Nat)   -- 310.9a/310.12a: player who, the battle b's controller, names its protector pl (accepted once, an opponent, Siege on the battlefield)
  | up (pl i : Nat)   -- 116.2b/702.37e/708.8 (R21): player pl, holding priority, turns face-down permanent i they control face up (special action: no stack, pl keeps priority, 116.3)
  | exileSA (pl i k : Nat)   -- 116.2/702.170a,b/702.143a,b (R31): player pl, holding priority on their own turn, exiles hand card i through its k-th exile-from-hand special action (plot: main phase, empty stack), paying its cost; no stack, pl keeps priority
  | sa (pl k : Nat)   -- item 0 (12-09): GENERIC special action (116.2): player pl, holding priority, takes the rules' k-th special action (Rules.sa k: legality + Kept effect, SAct); no stack, pl keeps priority

def fsOf (s : FC) : FS := ⟨s.pos, s.cc.c.ps, s.again⟩

/-- cards in player pl's hand -/
def handSize (g : Game) (pl : Nat) : Nat := (g.objs.filter (isZ .hand pl)).length

/-- 402.2: pl has more cards in hand than the maximum hand size in effect now -/
def overMax (R : Rules) (g : Game) (pl : Nat) : Bool :=
  match R.maxHand g pl with
  | none => false
  | some m => decide (m < handSize g pl)

/-- 712.8/701.27a (R34): turn the listed permanents over in the back-face record, one after the other
(as TransformLoop.turnOverG true: back face up -> front, else back) -/
def flipT (l : List Nat) (tb : List (Nat × Nat)) : List (Nat × Nat) :=
  l.foldl (fun tb i => if tb.any (·.1 == i) then tb.filter (·.1 != i) else (i, 1) :: tb) tb

/-- Lower controller selections receive earlier timestamps within their APNAP group. -/
def dnOrderKey (id : Nat) : Nat := 2 ^ 49 + id

def dnTargets (g : Game) : List GO :=
  (g.objs.filter (fun o => onBf o && (g.tfq.find? (·.1 == o.p.id)).isSome)).mergeSort fun a b =>
    let ca := ctlLive g a
    let cb := ctlLive g b
    let ra := rank g.pls.length g.apl ca
    let rb := rank g.pls.length g.apl cb
    ra < rb || (ra == rb && g.picks (ca, dnOrderKey a.p.id) ≤ g.picks (cb, dnOrderKey b.p.id))

private def dnAllocate : List GO → Game → Game × (Nat → Nat)
  | [], g => (g, fun _ => g.fresh)
  | o :: remaining, g =>
    let next := StickerClock.renew { g with fresh := g.fresh + 1 } o.p.id
    let rest := dnAllocate remaining next
    (rest.1, fun id => if id == o.p.id then g.fresh else rest.2 id)

private theorem dnAllocate_fresh (targets : List GO) (g : Game) :
    g.fresh ≤ (dnAllocate targets g).1.fresh := by
  induction targets generalizing g with
  | nil => exact Nat.le_refl _
  | cons o rest ih =>
    let next := StickerClock.renew { g with fresh := g.fresh + 1 } o.p.id
    have advance : g.fresh + 1 ≤ next.fresh := by simp [next, StickerClock.renew]
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) advance) (ih next)

private theorem dnAllocate_stamp (targets : List GO) (g : Game) (id : Nat) :
    g.fresh ≤ (dnAllocate targets g).2 id := by
  induction targets generalizing g with
  | nil => exact Nat.le_refl _
  | cons o rest ih =>
    let next := StickerClock.renew { g with fresh := g.fresh + 1 } o.p.id
    have advance : g.fresh + 1 ≤ next.fresh := by simp [next, StickerClock.renew]
    change _ ≤ if id == o.p.id then _ else (dnAllocate rest next).2 id
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) advance) (ih next)

private theorem dnAllocate_ext_other (targets : List GO) (g : Game) (tag : Nat)
    (other : tag ≠ StickerTrace.tag) : (dnAllocate targets g).1.ext tag = g.ext tag := by
  induction targets generalizing g with
  | nil => rfl
  | cons o rest ih =>
    exact (ih (StickerClock.renew { g with fresh := g.fresh + 1 } o.p.id)).trans
      (StickerClock.renew_ext_other _ _ tag other)

def dnStamp (g : Game) (id : Nat) : Nat := (dnAllocate (dnTargets g) g).2 id

theorem dnStamp_le (g : Game) (id : Nat) : g.fresh ≤ dnStamp g id :=
  dnAllocate_stamp _ _ _

theorem dnStamp_order_two (g : Game) (a b : GO) (order : dnTargets g = [a, b])
    (distinct : a.p.id ≠ b.p.id) : dnStamp g a.p.id < dnStamp g b.p.id := by
  simp [dnStamp, order, dnAllocate, Ne.symm distinct, StickerClock.renew]
  omega

/-- Read the face selected by the day/night change. Card data without
complete printed profiles continues to use its existing face callback. -/
def dnPrintedFace (g : Game) (o : GO) : Option SB.Perm :=
  if o.lay == Lay.tdfc && o.nrm.isSome then
    if g.tback.any (·.1 == o.p.id) then o.alt.head? else o.nrm
  else none

def dnObject (g : Game) (stamp : Nat) (o : GO) : GO :=
  if onBf o && (g.tfq.find? (·.1 == o.p.id)).isSome then
    match dnPrintedFace g o with
    | some face => wearPrintedFace stamp face o
    | none => tfO { g with fresh := stamp } o
  else o

theorem dnObject_kept (g : Game) (stamp : Nat) : Kept (dnObject g stamp) := by
  intro o
  unfold dnObject
  split
  · split
    · exact wearPrintedFace_kept _ _ o
    · exact ⟨(tfO_pure _ o).1, (tfO_pure _ o).2.1, (tfO_pure _ o).2.2,
        (tfO_keep _ o).1, (tfO_keep _ o).2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def dnO (g : Game) (o : GO) : GO := dnObject g (dnStamp g o.p.id) o

theorem dnO_pure (g : Game) : Pure (dnO g) := fun o =>
  ⟨(dnObject_kept g _ o).1, (dnObject_kept g _ o).2.1, (dnObject_kept g _ o).2.2.1⟩

theorem dnO_unchanged (g : Game) (o : GO)
    (absent : g.tfq.find? (·.1 == o.p.id) = none) : dnO g o = o := by
  simp [dnO, dnObject, absent]

/-- Transform and convert share history, but are distinct from turning a card face up or down. -/
def faceTurnTag : Nat := 111

def faceTurnEvent (object : Nat) (converted : Bool) : Event :=
  .ext faceTurnTag [(object : Int), if converted then 1 else 0]

/-- Day/night transforms use APNAP order and each controller's selection.
Each permanent's stickers take their timestamps immediately after it. -/
def dnTf (X : RCtx) (l : List Nat) (g : Game) : Game :=
  let ids := l.filter (fun i => faceTurnPermitted g i)
  let turned := { g with tback := flipT ids g.tback }
  let request := { turned with tfq := ids.map (fun i => (i, X.dnFace turned i)) }
  let targets := dnTargets request
  let result := dnAllocate targets request
  { turned with objs := g.objs.map (fun o => dnObject request (result.2 o.p.id) o),
                fresh := result.1.fresh, ext := result.1.ext,
                evs := g.evs ++ targets.map (fun o => faceTurnEvent o.p.id false) }

theorem dnTf_ext_other (X : RCtx) (l : List Nat) (g : Game) (tag : Nat)
    (other : tag ≠ StickerTrace.tag) : (dnTf X l g).ext tag = g.ext tag := by
  let ids := l.filter (fun i => faceTurnPermitted g i)
  let turned := { g with tback := flipT ids g.tback }
  let request := { turned with tfq := ids.map (fun i => (i, X.dnFace turned i)) }
  exact dnAllocate_ext_other (dnTargets request) request tag other

theorem dnTf_fresh_le (X : RCtx) (l : List Nat) (g : Game) : g.fresh ≤ (dnTf X l g).fresh := by
  let ids := l.filter (fun i => faceTurnPermitted g i)
  let turned := { g with tback := flipT ids g.tback }
  let request := { turned with tfq := ids.map (fun i => (i, X.dnFace turned i)) }
  exact dnAllocate_fresh (dnTargets request) request

theorem dnTf_fresh_of_target (X : RCtx) (l : List Nat) (g : Game) (o : GO)
    (mem : o ∈ g.objs) (battlefield : onBf o = true) (listed : o.p.id ∈ l)
    (up : faceTurnPermitted g o.p.id = true) : g.fresh + 1 ≤ (dnTf X l g).fresh := by
  let ids := l.filter (fun i => faceTurnPermitted g i)
  let turned := { g with tback := flipT ids g.tback }
  let request := { turned with tfq := ids.map (fun i => (i, X.dnFace turned i)) }
  have inQueue : (request.tfq.find? (·.1 == o.p.id)).isSome = true := by
    rw [List.isSome_find?]
    exact List.any_eq_true.mpr ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, by simp [up]⟩), by simp⟩
  have target : o ∈ dnTargets request := by
    simp only [dnTargets, List.mem_mergeSort, List.mem_filter, Bool.and_eq_true]
    exact ⟨mem, battlefield, inQueue⟩
  change _ ≤ (dnAllocate (dnTargets request) request).1.fresh
  cases order : dnTargets request with
  | nil => simp [order] at target
  | cons first rest =>
    let next := StickerClock.renew { request with fresh := g.fresh + 1 } first.p.id
    have advance : g.fresh + 1 ≤ next.fresh := by simp [next, StickerClock.renew]
    exact Nat.le_trans advance (dnAllocate_fresh rest next)

theorem dnTf_idz (X : RCtx) (l : List Nat) (g : Game) :
    (dnTf X l g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [dnTf, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (dnObject_kept _ _ o).1, (dnObject_kept _ _ o).2.1]

theorem dnTf_zt (X : RCtx) (l : List Nat) (g : Game) :
    (dnTf X l g).objs.map zt = g.objs.map zt := by
  simp only [dnTf, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, zt, (dnObject_kept _ _ o).2.1, (dnObject_kept _ _ o).2.2.1]

theorem dnTf_ok (X : RCtx) (l : List Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (dnTf X l c.ps.s.g) c) ∧ Valid₆ (setGame (dnTf X l c.ps.s.g) c).ps.s :=
  ⟨setGame_inv_of_fresh_le _ c h (dnTf_idz X l _) (dnTf_fresh_le X l _) (dnTf_zt X l _),
   v6_of_back c.ps.s _ (keeps_of_map _ _ (dnTf_idz X l _).symm) (fun x hx _ => hx) h6⟩

/-- 702.145c/f, 703.4b (R34, GAPS 341): entering the untap step, after the phasing event and before untapping,
the permanents the day/night of this turn transforms (card data X.dnFlipL, on the board of that moment);
any other step: nothing. R37: with a new timestamp and the face data (dnTf) -/
def dnEnter (X : RCtx) (p : TurnPos) (g : Game) : Game :=
  if p.step = .untap then dnTf X (X.dnFlipL X.dnNow g) g else g

private theorem phasePrepare_one_ok (id : Nat) (c : CS) (h : Inv c)
    (h6 : Valid₆ c.ps.s) :
    let copied := setGame (PrepareOne.ensureCopy prepareSpellProfile c.ps.s.g id) c
    Inv copied ∧ Valid₆ copied.ps.s := by
  let effect := EffI.prepareCopy id prepareSpellProfile
  change Inv (setGame (effect.run c.ps.s.g) c) ∧ Valid₆ (setGame (effect.run c.ps.s.g) c).ps.s
  refine ⟨⟨effect.valid _ h.1, ⟨?_, CR.GameValidStack.EffI.valid5 effect _ h.2.1.2.1, h.2.1.2.2⟩, ?_⟩, ?_⟩
  · intro entry present spell
    obtain ⟨source, member, identity, zone⟩ := h.2.1.1 entry present spell
    exact ⟨source, PrepareOne.ensureCopy_mem _ _ _ _ member, identity, zone⟩
  · intro o member token
    rcases PrepareOne.ensureCopy_cases prepareSpellProfile c.ps.s.g id with same | ⟨source, inset, _, same⟩
    · exact h.2.2 o (by simpa only [effect, setGame, EffI.run, same] using member) token
    · simp only [effect, setGame, EffI.run, same, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact h.2.2 o old token
      · simp [PrepareOne.copyObject] at token
  · exact v6_of_back c.ps.s _ (CR.GameValidStack.EffI.back effect _) (fun _ present _ => present) h6

theorem phasePrepare_ok (returning : List (Nat × Bool)) (c : CS) (h : Inv c)
    (h6 : Valid₆ c.ps.s) :
    let copied := setGame (phasePrepare returning c.ps.s.g) c
    Inv copied ∧ Valid₆ copied.ps.s := by
  induction returning generalizing c with
  | nil => exact ⟨h, h6⟩
  | cons entry rest ih =>
    let copied := setGame (PrepareOne.ensureCopy prepareSpellProfile c.ps.s.g entry.1) c
    have first := phasePrepare_one_ok entry.1 c h h6
    exact ih copied first.1 first.2

/-- 502.1–3: phase, apply the current day/night designation, then
untap. Untap eligibility therefore sees the active face. -/
def enterPDN (X : RCtx) (p : TurnPos) (g : Game) : Game :=
  if p.step = .untap then
    untapPermanents p.active (dnEnter X p (phasePrepare g.out (phStep p.active g)))
  else enter p g

theorem enterPDN_other (X : RCtx) (p : TurnPos) (g : Game) (other : p.step ≠ .untap) :
    enterPDN X p g = dnEnter X p (enterP p g) := by
  simp [enterPDN, dnEnter, enterP, other]

/-- W3 (505.4, 703.4f, 715.3c): o is a Saga permanent ap controls with one or more chapter abilities
(live layer 6, kwP6) -/
def sagaOn (g : Game) (ap : Nat) (o : GO) : Bool :=
  let types := UNow.tyU g.tbase g o
  o.zone == .battlefield && seatAllowed g ap o.p.ctrl &&
    types.ctype.testBit SB.CT.enchantment && types.subs.contains Sub.saga &&
    (kwP6 g o).any (fun v => v.1 == kwChapter)

theorem sagaOn_subtype (g : Game) (ap : Nat) (o : GO) (selected : sagaOn g ap o = true) :
    Sub.saga ∈ (UNow.tyU g.tbase g o).subs := by
  simp only [sagaOn, Bool.and_eq_true, List.contains_iff_mem] at selected
  exact selected.1.2

/-- W3: extension-event tag of a lore counter put on a Saga: [id, lore before, lore after] -/
def loreTag : Nat := 60

/-- W3 (715.2b): the events of the lore-counter action, one per Saga: [id, lore before, lore after] -/
def loreEvs (p : TurnPos) (g : Game) : List Event :=
  if p.step = .main1 then
    (g.objs.filter (sagaOn g p.active)).map fun o => Event.ext loreTag [(o.p.id : Int), (o.p.lore : Int), ((o.p.lore + 1 : Nat) : Int)]
  else []

/-- W3 (505.4, 703.4f, 715.3c): entering the active player's precombat main phase, the turn-based
action puts a lore counter on each Saga they control with one or more chapter abilities (no stack),
logging loreEvs -/
def loreG (p : TurnPos) (g : Game) : Game :=
  if p.step = .main1 then
    let targets := g.objs.filter (sagaOn g p.active)
    let keys := targets.map (fun o => [Int.ofNat o.p.id, SpecialCounterKind.lore.key])
    { g with
      objs := g.objs.map (fun o => if sagaOn g p.active o then
        { o with p := { o.p with lore := o.p.lore + 1 } } else o)
      evs := g.evs ++ loreEvs p g
      fresh := g.fresh + (if keys.isEmpty then 0 else 1)
      ext := fun tag => if tag = counterStampTag then
        keys.map (fun key => key ++ [Int.ofNat g.fresh]) ++
          (g.ext tag).filter (fun row => !keys.contains (row.take 2))
      else g.ext tag }
  else g

#guard
  let chapter : SB.Perm :=
    { id := 1, ctrl := 0, name := 7, tough := 0, damage := 0, dt := false, legend := false,
      kwp := [(kwChapter, 3)] }
  let saga : GO := { p := chapter, zone := .battlefield }
  let other : GO := { p := { chapter with id := 2, name := 8 }, zone := .battlefield }
  let g : Game :=
    { objs := [saga, other], pls := [], fresh := 3,
      tbase := fun name => ⟨2 ^ SB.CT.enchantment, false, if name == 7 then [Sub.saga] else []⟩ }
  let phase : TurnPos := ⟨1, 0, .main1⟩
  let lostSubtype := { g with teffs := [(1, true, 2 ^ SB.CT.enchantment, false, [], false, fun _ => false)] }
  let noEnchantment := { g with tbase := fun _ => ⟨2 ^ SB.CT.artifact, false, [Sub.saga]⟩ }
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let otherSaga : GO := { saga with p := { chapter with id := 2, ctrl := 1 } }
  let shared :=
    { g with
      objs := [saga, otherSaga]
      pls := [live, live]
      team := some (fun _ => 0)
      sharedTurnOption := true }
  ((loreG phase g).objs.map (·.p.lore)) == [1, 0] &&
    ((loreG phase lostSubtype).objs.map (·.p.lore)) == [0, 0] &&
    ((loreG phase noEnchantment).objs.map (·.p.lore)) == [0, 0] &&
    ((loreG phase shared).objs.map (·.p.lore)) == [1, 1]

theorem loreG_fresh_le (p : TurnPos) (g : Game) : g.fresh ≤ (loreG p g).fresh := by
  unfold loreG
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem loreG_stamp (p : TurnPos) (g : Game) (o : GO) (phase : p.step = .main1)
    (mem : o ∈ g.objs) (saga : sagaOn g p.active o = true) :
    [Int.ofNat o.p.id, SpecialCounterKind.lore.key, Int.ofNat g.fresh] ∈
      (loreG p g).ext counterStampTag := by
  simp only [loreG, phase, if_true]
  exact List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, saga⟩)))

/-- W4 (505.3, 505.5, 703.4e, 718.4, 904.9): the variant's game-level turn-based action (Rules.tba, a
special-action record: objects changed in place, extension records, events, die rolls, face-down record)
taken as the active player's precombat main phase begins (505.3, 505.5: the only steps with such actions) when its condition holds -/
def tbaG (R : Rules) (p : TurnPos) (g : Game) : Game :=
  if p.step = .main1 && R.tba.ok p g p.active then R.tba.run p.active g else g

theorem tbaG_idz (R : Rules) (p : TurnPos) (g : Game) :
    (tbaG R p g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold tbaG; split
  · simp only [SAct.run, List.map_map]; apply List.map_congr_left; intro o _
    simp [Function.comp, (R.tba.hh p.active g o).1, (R.tba.hh p.active g o).2.1]
  · rfl

theorem tbaG_zt (R : Rules) (p : TurnPos) (g : Game) : (tbaG R p g).objs.map zt = g.objs.map zt := by
  unfold tbaG; split
  · simp only [SAct.run, List.map_map]; apply List.map_congr_left; intro o _
    simp [Function.comp, zt, (R.tba.hh p.active g o).2.1, (R.tba.hh p.active g o).2.2.1]
  · rfl

theorem tbaG_ok (R : Rules) (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (tbaG R p c.ps.s.g) c) ∧ Valid₆ (setGame (tbaG R p c.ps.s.g) c).ps.s :=
  ⟨setGame_inv_of_fresh_le _ c h (tbaG_idz R p _) (by unfold tbaG; split <;> simp [SAct.run]) (tbaG_zt R p _),
   v6_of_back c.ps.s _ (keeps_of_map _ _ (tbaG_idz R p _).symm) (fun x hx _ => hx) h6⟩

/-- 504.1 / 805.4b: draw once for each live active teammate in shared turns.
Ordinary turns draw once for the active player. -/
def drawStepSeats (ap : Nat) (g : Game) : List Nat :=
  if teamTurns g then (mates g ap).filter (fun seat => (g.pls[seat]?).any (fun pl => !pl.lost))
  else [ap]

/-- 514.1 / 805.4: each live player taking the turn checks their own hand limit. -/
def turnOverMax (R : Rules) (g : Game) (ap : Nat) : Bool :=
  (drawStepSeats ap g).any (overMax R g)

/-- The active team supplies its order. The selection of seats does not
depend on that choice. -/
def drawStepOrder (X : RCtx) (ap : Nat) (g : Game) : List Nat :=
  (drawStepSeats ap g).mergeSort (fun a b => decide (X.drawRank g ap a ≤ X.drawRank g ap b))

theorem drawStepOrder_perm (X : RCtx) (ap : Nat) (g : Game) :
    (drawStepOrder X ap g).Perm (drawStepSeats ap g) := List.mergeSort_perm _ _

def drawStepC (X : RCtx) (ap : Nat) (g : Game) : Game :=
  (drawStepOrder X ap g).foldl (fun state seat => drawC X seat state) g

theorem drawStepC_preserves (X : RCtx) (ap : Nat) (g : Game) (P : Game → Prop)
    (h : P g) (step : ∀ state seat, P state → P (drawC X seat state)) :
    P (drawStepC X ap g) := by
  unfold drawStepC
  induction drawStepOrder X ap g generalizing g with
  | nil => exact h
  | cons seat seats ih => exact ih _ (step _ _ h)

/-- entering a step in the full flow: the draw step's draw (504.1) goes through draw
replacement effects (614.11) and is followed by SBAs/triggers like any other draw -/
def entW0 (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : WG :=
  if p.step = .draw then
    window (wsys R.abil) R.table.n p.active { s with g := drawStepC X p.active s.g }
  -- 514.1 before 514.2: over maximum hand size, damage stays until the discard (discG)
  else if p.step = .cleanup && turnOverMax R s.g p.active then s
  else { s with g := tbaG R p (loreG p (enterPDN X p s.g)) }   -- W4: the variant turn-based action (tbaG); R31: 502.1/702.26a phasing in the untap step; R34: 703.4b/702.145c/f day/night transforms; W3: 505.4/703.4f lore counters

/-- the day/night transforms keep every loop invariant (R34; R37: objects change in place, ids/zones kept) -/
theorem dnEnter_ok (X : RCtx) (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (dnEnter X p c.ps.s.g) c) ∧ Valid₆ (setGame (dnEnter X p c.ps.s.g) c).ps.s := by
  unfold dnEnter; split
  · exact dnTf_ok X _ c h h6
  · exact ⟨h, h6⟩

theorem enterPDN_ok (X : RCtx) (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (enterPDN X p c.ps.s.g) c) ∧ Valid₆ (setGame (enterPDN X p c.ps.s.g) c).ps.s := by
  unfold enterPDN
  split
  · let phased := setGame (phStep p.active c.ps.s.g) c
    have first := phStep_ok p.active c h h6
    let copied := setGame (phasePrepare c.ps.s.g.out phased.ps.s.g) phased
    have copies := phasePrepare_ok c.ps.s.g.out phased first.1 first.2
    let face := setGame (dnEnter X p copied.ps.s.g) copied
    have second := dnEnter_ok X p copied copies.1 copies.2
    exact untapPermanents_ok p.active face second.1 second.2
  · exact enter_ok p c h h6

theorem loreO_idz (p : TurnPos) (g : Game) :
    (loreG p g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold loreG; split
  · simp only [List.map_map]; apply List.map_congr_left; intro o _
    simp only [Function.comp]; split <;> rfl
  · rfl

theorem loreO_zt (p : TurnPos) (g : Game) : (loreG p g).objs.map zt = g.objs.map zt := by
  unfold loreG; split
  · simp only [List.map_map]; apply List.map_congr_left; intro o _
    simp only [Function.comp]; split <;> rfl
  · rfl

/-- W3: the lore-counter action keeps every loop invariant (objects change in place, ids/zones kept) -/
theorem loreG_ok (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (loreG p c.ps.s.g) c) ∧ Valid₆ (setGame (loreG p c.ps.s.g) c).ps.s :=
  ⟨setGame_inv_of_fresh_le _ c h (loreO_idz p _) (loreG_fresh_le p _) (loreO_zt p _),
   v6_of_back c.ps.s _ (keeps_of_map _ _ (loreO_idz p _).symm) (fun x hx _ => hx) h6⟩

theorem entW0_ok (R : Rules) (X : RCtx) (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv { c with ps := { c.ps with s := entW0 R X p c.ps.s } } ∧ Valid₆ (entW0 R X p c.ps.s) := by
  unfold entW0; split
  · let g := c.ps.s.g
    let d := drawStepC X p.active g
    have f : Valid12 d ∧ Keeps g d ∧ Keeps d g ∧ Valid₅ d := by
      apply drawStepC_preserves X p.active g
        (fun state => Valid12 state ∧ Keeps g state ∧ Keeps state g ∧ Valid₅ state)
      · exact ⟨h.1, fun o ho hz => ⟨o, ho, rfl, hz⟩,
          fun o ho hz => ⟨o, ho, rfl, hz⟩, h.2.1.2.1⟩
      · intro state seat hs
        have facts := drawC_facts X seat state hs.1
        refine ⟨facts.1, ?_, ?_, facts.2.2.2 hs.2.2.2⟩
        · intro o ho hz
          obtain ⟨o', ho', hid, hz'⟩ := hs.2.1 o ho hz
          obtain ⟨o'', ho'', hid', hz''⟩ := facts.2.1 o' ho' hz'
          exact ⟨o'', ho'', hid'.trans hid, hz''⟩
        · intro o ho hz
          obtain ⟨o', ho', hid, hz'⟩ := facts.2.2.1 o ho hz
          obtain ⟨o'', ho'', hid', hz''⟩ := hs.2.2.1 o' ho' hz'
          exact ⟨o'', ho'', hid'.trans hid, hz''⟩
    have hw : WinOK (setGame d c).ps.s := by
      refine ⟨?_, f.2.2.2, h.2.1.2.2⟩
      intro x hx hsp
      obtain ⟨o, ho, hid, hz⟩ := h.2.1.1 x hx hsp
      obtain ⟨o', ho', hid', hz'⟩ := f.2.1 o ho hz
      exact ⟨o', ho', hid'.trans hid, hz'⟩
    have w := window_valid4 R.abil R.table.n p.active _ hw
    refine ⟨⟨window_valid R.abil _ _ _ f.1, ⟨w.1, w.2, ?_⟩, window_tokens R.abil _ _ _⟩, ?_⟩
    · intro v hv
      have ready := (game_window_ready R.abil R.table.n p.active (setGame d c).ps.s).2
      change v ∈ (window (wsys R.abil) R.table.n p.active (setGame d c).ps.s).pend at hv
      rw [ready] at hv
      cases hv
    · exact window_v6 R.abil _ _ _ (v6_of_back c.ps.s _ f.2.2.1 (fun x hx _ => hx) h6)
  · split
    · exact ⟨h, h6⟩
    · have e := enterPDN_ok X p c h h6
      have lore := loreG_ok p _ e.1 e.2
      exact tbaG_ok R p _ lore.1 lore.2

theorem numb_ge : ∀ (k : Nat) (l : List DT), ∀ d ∈ numb k l, k ≤ d.uid
  | _, [], d, h => by simp [numb] at h
  | k, x :: xs, d, h => by
    simp only [numb, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (numb_ge (k + 1) xs d h)

theorem dfire_not_spell (d : DT) (evs) (w : Waiting (Nat × Nat)) (hw : w ∈ dfire d evs) : isSpell w.ab = false := by
  unfold dfire at hw; split at hw
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact trig_not_spell _ _
  · split at hw
    · rw [List.mem_singleton.mp hw]; exact trig_not_spell _ _
    · cases hw

/-- step code for the 603.2b begin event -/
def stepCode : Step → Nat
  | .untap => 0 | .upkeep => 1 | .draw => 2 | .main1 => 3 | .beginCombat => 4 | .attackers => 5
  | .blockers => 6 | .damage => 7 | .endCombat => 8 | .main2 => 9 | .endStep => 10 | .cleanup => 11

/-- Match the beginning of a specific step, regardless of the active seat. -/
def beginsStep (step : Step) : Event → Bool
  | .begin code _ => code == stepCode step
  | _ => false

theorem multT_sub (fx once g l) (w : Waiting (Nat × Nat)) (h : w ∈ multT fx once g l) : w ∈ l :=
  (List.mem_filter.mp (TrigMulti.more_sub _ _ w h)).1

theorem multT_none (g : Game) (l : List (Waiting (Nat × Nat))) : multT (fun _ => []) (fun _ => false) g l = l := by
  simp [multT, TrigMulti.more_none, TrigMulti.onceT]

/-- the step-begin triggers (and, R31, delayed triggers firing then): 603.2d/603.2h apply to them
(fx/once: the Rules' extra-trigger effects and once-each-turn abilities; the defaults: none);
`more`: further events of the step's turn-based action (702.26a phasing: 603.10b phasedOut) -/
def begT (abil : GO → List GPat) (p : TurnPos) (s : WG) (fx : Game → List (Waiting (Nat × Nat) → Nat) := fun _ => [])
    (once : (Nat × Nat) → Bool := fun _ => false) (more : List Event := []) : WG :=
  let ev := Event.begin (stepCode p.step) p.active :: more
  let ds := s.dels.filter (DT.alive s.g)   -- 611.2b/514.2: a duration that ended is over
  { s with g := { s.g with drefs := s.g.drefs ++ drefsOf ds (fun _ => ev), evs := s.g.evs ++ [Event.begin (stepCode p.step) p.active] },   -- W3 (500.1, 506.8d-f): the step-begin event also goes into the game log (the turn-based actions log their own: phStep, loreG)
           dels := ds.filter (fun d => dleft d ev),
           pend := s.pend ++ multT fx once s.g (collect abil s.g s.g ev ++ ds.flatMap (fun d => dfire d ev)) }

/-- 502.1/702.26a: the phasedOut events of the untap step's phasing event (none in other steps) -/
def phEvs (p : TurnPos) (g : Game) : List Event :=
  if p.step = .untap then (phOutIds g p.active).map Event.phasedOut else []

/-- Event batch emitted by the variant action after the lore step. -/
def stepTbaEvents (R : Rules) (X : RCtx) (p : TurnPos) (g : Game) : List Event :=
  let ready := loreG p (enterPDN X p g)
  if p.step = .main1 && R.tba.ok p ready p.active then R.tba.ev p.active ready else []

/-- Day/night changes occur after phasing and before untapping. Use the resulting
suffix so the step collects each transform without duplicating phasing events. -/
def entryFaceTurnEvents (p : TurnPos) (before entered : Game) : List Event :=
  if p.step = .untap then entered.evs.drop (phStep p.active before).evs.length else []

/-- Check the board after the step's turn-based action and event collection. -/
def queueStateTriggers (s : WG) : WG :=
  { s with pend := s.pend ++ stateTriggerWaits s s.g }

theorem queueStateTriggers_has (s : WG) (w : Waiting (Nat × Nat))
    (ready : w ∈ stateTriggerWaits s s.g) : w ∈ (queueStateTriggers s).pend :=
  List.mem_append_right _ ready

def entW (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : WG :=
  let entered := entW0 R X p s
  queueStateTriggers (begT R.abil p entered R.tmore R.tonce
    (phEvs p s.g ++ entryFaceTurnEvents p s.g entered.g ++ loreEvs p s.g ++ stepTbaEvents R X p s.g))

theorem entW_state_trigger (R : Rules) (X : RCtx) (p : TurnPos) (s : WG)
    (w : Waiting (Nat × Nat))
    (ready : let entered := entW0 R X p s
      let begun := begT R.abil p entered R.tmore R.tonce
        (phEvs p s.g ++ entryFaceTurnEvents p s.g entered.g ++ loreEvs p s.g ++ stepTbaEvents R X p s.g)
      w ∈ stateTriggerWaits begun begun.g) :
    w ∈ (entW R X p s).pend :=
  queueStateTriggers_has _ w ready

theorem entW_ok (R : Rules) (X : RCtx) (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv { c with ps := { c.ps with s := entW R X p c.ps.s } } ∧ Valid₆ (entW R X p c.ps.s) := by
  have e := entW0_ok R X p c h h6
  refine ⟨⟨e.1.1, ⟨e.1.2.1.1, e.1.2.1.2.1, ?_⟩, e.1.2.2⟩, e.2⟩
  intro w hw
  rcases List.mem_append.mp hw with hw | state
  · rcases List.mem_append.mp hw with hw | hw
    · exact e.1.2.1.2.2 w hw
    · rcases List.mem_append.mp (multT_sub _ _ _ _ w hw) with hw | hw
      · exact collect_not_spell _ _ _ _ w hw
      · obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hw
        exact dfire_not_spell d _ w hd
  · exact tab_not_spell _ _ w (List.mem_append_right _ (stateTriggerWaits_member _ _ w state).1)

/-- 800.4a / 102.1 / 805.4: advance to the next live seat, or the next live
opposing team in Two-Headed Giant. The seat represents that team's turn. -/
def nextSeat (n : Nat) (g : Game) (cur : Nat) : Nat :=
  let live := nextSeatOffset n g cur (fun _ => true)
  let opposing := if teamTurns g then
    nextSeatOffset n g cur (fun seat => teamOf g seat != teamOf g cur)
    else none
  (cur + 1 + ((opposing.orElse (fun _ => live)).getD 0)) % n

/-- If an opposing team has a live seat, the next normal turn belongs to an opposing team. -/
theorem nextSeat_opposing (n : Nat) (g : Game) (cur : Nat) (hs : teamTurns g = true)
    (h : ∃ k, k < n ∧ (g.pls[(cur + 1 + k) % n]?).any (fun x => !x.lost) = true ∧
      teamOf g ((cur + 1 + k) % n) ≠ teamOf g cur) :
    teamOf g (nextSeat n g cur) ≠ teamOf g cur := by
  obtain ⟨k, hk, hteam⟩ := opposingOffset_some n g cur h
  simpa [nextSeat, hs, hk] using hteam

/-- If a shared-turn recipient leaves, a live teammate can still
represent the team that was granted the turn. -/
def extraTurnSeat (n : Nat) (g : Game) (player : Nat) : Option Nat :=
  if player < n then
    if (g.pls[player]?).any (fun seat => !seat.lost) then some player
    else if teamTurns g then
      (List.range n).find? fun seat =>
        (g.pls[seat]?).any (fun state => !state.lost) && teamOf g seat == teamOf g player
    else none
  else none

theorem extraTurnSeat_live (n : Nat) (g : Game) (player seat : Nat)
    (chosen : extraTurnSeat n g player = some seat) :
    seat < n ∧ (g.pls[seat]?).any (fun state => !state.lost) = true ∧ teamOf g seat = teamOf g player := by
  unfold extraTurnSeat at chosen
  split at chosen
  · rename_i bounded
    split at chosen
    · rename_i live
      cases chosen
      exact ⟨bounded, live, rfl⟩
    · split at chosen
      · have valid := List.find?_some chosen
        simp only [Bool.and_eq_true, beq_iff_eq] at valid
        exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some chosen), valid⟩
      · contradiction
  · contradiction

def xtOK (n : Nat) (g : Game) (pl : Nat) : Bool := (extraTurnSeat n g pl).isSome

/-- The first pending grant that can still be represented. Keep its
original recipient to consume the corresponding queue entry. -/
def xtNext (n : Nat) (g : Game) : Option Nat := g.xturns.find? (xtOK n g)
def advanceG (n : Nat) (g : Game) (attacked : Bool) (p : TurnPos) : TurnPos :=
  let q := if sharedPoison g = true ∧ p.turn = 1 ∧ p.step = .upkeep then
    { p with step := .main1 } else advance n attacked p
  if q.step = .untap then { q with active := ((xtNext n g).bind (extraTurnSeat n g)).getD (nextSeat n g p.active) } else q   -- 500.7 (R31): an extra turn first

end CR.GameValidAll

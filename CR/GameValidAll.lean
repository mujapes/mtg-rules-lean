import CR.GameValidStack
import CR.GameLand
import CR.DayNightPrev
import CR.Divide
import CR.Dig
/-!
# Everything at once: the full validity statement for whole games
(leaf file: new whole-game results go here so edits rebuild only this file)
-/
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
      have := ht x hx (htk ▸ hk); rw [hl] at this; cases this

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

def csOf (fs : FS) (pools : List Mana) : CS := ⟨fs.ps, pools⟩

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
    let c := (TMove.base m).applyT R ctr cpy dest tgt legal ⟨st.1.ps, st.2⟩
    ({ st.1 with ps := c.ps }, c.pools)

def frun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (a : Bool)
    (ms : List Move) (st : FS × List Mana) : FS × List Mana :=
  ms.foldl (fstep R ctr cpy dest tgt legal a) st

def FOK (st : FS × List Mana) : Prop := Inv ⟨st.1.ps, st.2⟩ ∧ Valid₆ st.1.ps.s

theorem fstep_ok (R ctr cpy dest tgt legal a) (st : FS × List Mana) (m : Move) (h : FOK st) :
    FOK (fstep R ctr cpy dest tgt legal a st m) := by
  unfold fstep; split
  · have e := enter_ok
      (if st.1.pos.step = .cleanup && st.1.again then st.1.pos else advance R.table.n a st.1.pos)
      ⟨st.1.ps, st.2⟩ h.1 h.2
    unfold advStep; dsimp only
    exact ⟨e.1, e.2⟩
  · exact tplayT_ok R ctr cpy dest tgt legal [.base m] ⟨st.1.ps, st.2⟩ h.1 h.2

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
  drops : Nat := 0     -- 305.2: lands played this turn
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
  | castC (i md x : Nat) (tg : List Tgt) (alt : Option Nat := none) (adds : List Nat := []) (dv : List Nat := [])   -- 601.2: the priority holder casts hand card i (608.2g: or the player an effect lets cast object i now, Game.fcast) choosing mode md, X = x, targets tg, an alternative cost, additional costs and (601.2d) the division among targets
  | protect (who b pl : Nat)   -- 310.9a/310.12a: player who, the battle b's controller, names its protector pl (accepted once, an opponent, Siege on the battlefield)

def fsOf (s : FC) : FS := ⟨s.pos, s.cc.c.ps, s.again⟩

/-- cards in player pl's hand -/
def handSize (g : Game) (pl : Nat) : Nat := (g.objs.filter (isZ .hand pl)).length

/-- 402.2: pl has more cards in hand than the maximum hand size in effect now -/
def overMax (R : Rules) (g : Game) (pl : Nat) : Bool :=
  match R.maxHand g pl with
  | none => false
  | some m => decide (m < handSize g pl)

/-- entering a step in the full flow: the draw step's draw (504.1) goes through draw
replacement effects (614.11) and is followed by SBAs/triggers like any other draw -/
def entW0 (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : WG :=
  if p.step = .draw then
    window (wsys R.abil) R.table.n p.active { s with g := drawC X p.active s.g }
  -- 514.1 before 514.2: over maximum hand size, damage stays until the discard (discG)
  else if p.step = .cleanup && overMax R s.g p.active then s
  else { s with g := enter p s.g }

theorem entW0_ok (R : Rules) (X : RCtx) (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv { c with ps := { c.ps with s := entW0 R X p c.ps.s } } ∧ Valid₆ (entW0 R X p c.ps.s) := by
  unfold entW0; split
  · exact cmove_ok R (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) X
      (.draw p.active) { c := c } h h6
  · split
    · exact ⟨h, h6⟩
    · exact enter_ok p c h h6

/-- 603.7b: a delayed trigger's copies for these events: one per matching event if it has a
duration, else once if any event matches -/
def dfire (d : DT) (evs : List Event) : List (Waiting (Nat × Nat)) :=
  if d.lasting then (evs.filter d.pat).map (fun _ => ⟨d.ctrl, (d.src, 2 * d.k + 2)⟩)
  else if evs.any d.pat then [⟨d.ctrl, (d.src, 2 * d.k + 2)⟩] else []

/-- 603.7b: a one-shot delayed trigger is gone once it triggered -/
def dleft (d : DT) (evs : List Event) : Bool := d.lasting || !evs.any d.pat

/-- 603.7c: the references of the delayed triggers that fired, keyed by the stack key they fire as -/
def drefsOf (ds : List DT) (f : DT → List Event) : List ((Nat × Nat) × Nat × Zone) :=
  ds.flatMap (fun d => match d.ref with
    | some r => if (dfire d (f d)).isEmpty then [] else [((d.src, 2 * d.k + 2), r)]
    | none => [])

/-- 603.7a: number new delayed triggers k, k+1, ... -/
def numb (k : Nat) : List DT → List DT
  | [] => []
  | d :: ds => { d with uid := k } :: numb (k + 1) ds

theorem numb_ge : ∀ (k : Nat) (l : List DT), ∀ d ∈ numb k l, k ≤ d.uid
  | _, [], d, h => by simp [numb] at h
  | k, x :: xs, d, h => by
    simp only [numb, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (numb_ge (k + 1) xs d h)

/-- the events a delayed trigger may see: new since `from`, and not before it existed (603.7a) -/
def devs (g : Game) (frm : Nat) (d : DT) : List Event := g.evs.drop (max d.born frm)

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

/-- 603.2b: when a step begins, every "at the beginning of" ability triggers (they wait for the
next time a player would get priority, 503.1a/117.3) -/
def begT (abil : GO → List GPat) (p : TurnPos) (s : WG) : WG :=
  let ev := [Event.begin (stepCode p.step) p.active]
  let ds := s.dels.filter (DT.alive s.g)   -- 611.2b/514.2: a duration that ended is over
  { s with g := { s.g with drefs := s.g.drefs ++ drefsOf ds (fun _ => ev) },
           dels := ds.filter (fun d => dleft d ev),
           pend := s.pend ++ (collect abil s.g s.g ev ++ ds.flatMap (fun d => dfire d ev)) }

def entW (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : WG := begT R.abil p (entW0 R X p s)

theorem entW_ok (R : Rules) (X : RCtx) (p : TurnPos) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv { c with ps := { c.ps with s := entW R X p c.ps.s } } ∧ Valid₆ (entW R X p c.ps.s) := by
  have e := entW0_ok R X p c h h6
  refine ⟨⟨e.1.1, ⟨e.1.2.1.1, e.1.2.1.2.1, ?_⟩, e.1.2.2⟩, e.2⟩
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact e.1.2.1.2.2 w hw
  · rcases List.mem_append.mp hw with hw | hw
    · exact collect_not_spell _ _ _ _ w hw
    · obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hw
      exact dfire_not_spell d _ w hd

/-- 800.4a / 102.1: the next turn goes to the next player in turn order who is still in the game;
players who have left get no turns (if nobody is left in, the plain next seat) -/
def nextSeat (n : Nat) (g : Game) (cur : Nat) : Nat :=
  match (List.range n).find? (fun k => (g.pls[(cur + 1 + k) % n]?).any (fun x => !x.lost)) with
  | some k => (cur + 1 + k) % n
  | none => (cur + 1) % n

def advanceG (n : Nat) (g : Game) (attacked : Bool) (p : TurnPos) : TurnPos :=
  let q := advance n attacked p
  if q.step = .untap then { q with active := nextSeat n g p.active } else q

/-- the next turn position (cleanup repeats if something happened, 514.3a) -/
def pnext (R : Rules) (attacked : Bool) (fs : FS) : TurnPos :=
  if fs.pos.step = .cleanup && fs.again then fs.pos else
  match R.extra fs.pos with
  | some q => if q.active < R.table.n then q else advanceG R.table.n fs.ps.s.g attacked fs.pos
  | none => advanceG R.table.n fs.ps.s.g attacked fs.pos

def advStepX (R : Rules) (X : RCtx) (attacked : Bool) (fs : FS) : FS :=
  let p := pnext R attacked fs
  -- 500.11/614.10: a skipped step is passed as though it didn't exist: no turn-based actions,
  -- no "at the beginning of" triggers, no priority
  if R.skips p then
    { pos := p, again := false,
      ps := { s := fs.ps.s, active := p.active, holder := p.active, passes := 0, stepDone := true } }
  else
  let s := entW R X p fs.ps.s
  let act := p.step = .cleanup && cleanupActs s
  { pos := p, again := act,
    ps := { s := s, active := p.active, holder := p.active,
            passes := 0, stepDone := noPrio p.step && !act } }

/-- 603.2/603.3a: the events a move produced (outside SBA rounds, whose triggers the window collects
itself) trigger abilities, and waiting delayed triggers (603.7); leaves-the-battlefield abilities
look back to the state before the move -/
def trigC (abil : GO → List GPat) (pre : Game) (cc : CC) : CC :=
  let g := cc.c.ps.s.g
  let n0 := pre.evs.length
  -- 611.2b: a tied trigger sees this move's events only if its object was there before the move
  -- (look-back as for leaving, 603.10a); it is over once the object is gone
  -- 603.7a: delayed triggers this move created join, each with a fresh uid; they see only later events (born)
  let s := cc.c.ps.s
  let nd := numb s.dfresh g.dnew
  let fs := s.dels.filter (DT.alive pre) ++ nd.filter (DT.alive g)
  let nw := collect abil pre g (g.evs.drop n0) ++ fs.flatMap (fun d => dfire d (devs g n0 d))
  let g' := { g with dnew := [], drefs := g.drefs ++ drefsOf fs (devs g n0) }
  let ds' := (s.dels ++ nd).filter (fun d => dleft d (devs g n0 d) && DT.alive g d)
  { cc with c := { cc.c with ps := { cc.c.ps with s := { s with g := g', pend := s.pend ++ nw, dels := ds', dfresh := s.dfresh + g.dnew.length } } } }

theorem trigC_pt (abil pre) (cc : CC) : (trigC abil pre cc).c.ps.s.pt = cc.c.ps.s.pt := rfl

theorem trigC_ok (abil pre) (cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (trigC abil pre cc).c ∧ Valid₆ (trigC abil pre cc).c.ps.s := by
  refine ⟨⟨h.1, ⟨h.2.1.1, h.2.1.2.1, ?_⟩, h.2.2⟩, h6⟩
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact h.2.1.2.2 w hw
  · rcases List.mem_append.mp hw with hw | hw
    · exact collect_not_spell _ _ _ _ w hw
    · obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hw
      exact dfire_not_spell d _ w hd

/-- 115.10: the becomes-target event of stack entry x (controlled by ctl) for one chosen target -/
def tgtEv (x : Nat × Nat) (ix ctl : Nat) : Tgt → Event
  | .obj i => .target x.1 i ctl ix
  | .pl p => .targetPl x.1 p ctl ix

/-- 601.2c/602.2b: moves that put a spell or activated ability on the stack with its targets -/
def putsTgt : CMove → Bool
  | .t (.base (.cast _ _)) => true
  | .t (.base (.act _ _ _ _)) => true
  | _ => false

/-- 115.10: when a cast or activation pushed x onto the stack, one becomes-target event per chosen
target of x (tgt x), controlled by the player who cast/activated it (the priority holder, 117.1a);
any other outcome emits nothing -/
def tgtEvs (tgt : (Nat × Nat) → List Tgt) (m : CMove) (pre post : CC) : List Event :=
  if putsTgt m then
    match post.c.ps.s.stack with
    | x :: rest => if rest = pre.c.ps.s.stack then
        (if isSpell x then (tgt x).map (tgtEv x 0 pre.c.ps.holder) else match recOf post.c.ps.s x with
          | some r => r.2.map (tgtEv x (r.1 + 1) pre.c.ps.holder)
          | none => []) else []
    | [] => []
  else []

/-- append events to the game (nothing else changes) -/
def withEvs (cc : CC) (es : List Event) : CC :=
  { cc with c := setGame { cc.c.ps.s.g with evs := cc.c.ps.s.g.evs ++ es } cc.c }

theorem withEvs_ok (cc : CC) (es) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (withEvs cc es).c ∧ Valid₆ (withEvs cc es).c.ps.s :=
  ⟨setGame_inv _ cc.c h rfl rfl rfl, v6_of_back cc.c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h6⟩

/-- 603.3d: the targets chosen for the trigger w at log index i: its controller's choice input
(WG.tch) if any, otherwise the default choice `tgt` -/
def wch (tgt : (Nat × Nat) → List Tgt) (s : WG) (i : Nat) (w : Waiting (Nat × Nat)) : List Tgt :=
  match s.tch.find? (fun c => c.1 == i && c.2.1 == w.ctrl) with
  | some c => c.2.2
  | none => tgt w.ab

/-- the choice function for that one trigger -/
def wtg (tgt : (Nat × Nat) → List Tgt) (s : WG) (i : Nat) (w : Waiting (Nat × Nat)) : (Nat × Nat) → List Tgt :=
  fun y => if y = w.ab then wch tgt s i w else tgt y

/-- the triggers logged since the last announcement, each with its offset j (log index ann + j,
entry id efresh + j) -/
def newW (s : WG) : List (Waiting (Nat × Nat) × Nat) := (s.plog.drop s.ann).zipIdx

/-- 603.3d: a triggered ability's targets (the controller's choice `tgt`) checked by the loop's
target rule as it is put on the stack, source = its object -/
def trigOK (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (g : Game) (w : Waiting (Nat × Nat)) : Bool :=
  (tgt w.ab).all (legalG legal g w.ab.1)

/-- 603.3d + 115.10: the becomes-target events of triggered abilities put on the stack since the
last announcement (plog after ann) whose targets are legal, each with its controller -/
def annEvs (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : WG) : List Event :=
  (newW s).flatMap fun wj => if trigOK (wtg tgt s (s.ann + wj.2) wj.1) legal s.g wj.1 then
    (wch tgt s (s.ann + wj.2) wj.1).map (tgtEv wj.1.ab (s.efresh + wj.2 + 1) wj.1.ctrl) else []

/-- 603.3d: the newly logged triggers whose targets are not legal: removed from the stack -/
def annBad (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : WG) : List (Nat × Nat) :=
  ((newW s).filter fun wj => !trigOK (wtg tgt s (s.ann + wj.2) wj.1) legal s.g wj.1 && !isSpell wj.1.ab && !isWard wj.1.ab).map (·.1.ab)

/-- 603.3d: the records of the kept new triggers (entry id, key, chosen targets), in log order -/
def annRecs (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : WG) : List (Nat × (Nat × Nat) × List Tgt) :=
  (newW s).filterMap fun wj => if trigOK (wtg tgt s (s.ann + wj.2) wj.1) legal s.g wj.1 && !isSpell wj.1.ab then
    some (s.efresh + wj.2, wj.1.ab, wch tgt s (s.ann + wj.2) wj.1) else none

def dropAll (st : List (Nat × Nat)) (bad : List (Nat × Nat)) : List (Nat × Nat) := bad.foldl List.erase st

theorem dropAll_sub (bad : List (Nat × Nat)) : ∀ st y, y ∈ dropAll st bad → y ∈ st := by
  induction bad with
  | nil => intro st y h; exact h
  | cons b bs ih => intro st y h; exact List.mem_of_mem_erase (ih _ y h)

theorem dropAll_keep (bad : List (Nat × Nat)) (y : Nat × Nat) (hy : y ∉ bad) : ∀ st, y ∈ st → y ∈ dropAll st bad := by
  induction bad with
  | nil => intro st h; exact h
  | cons b bs ih =>
    intro st h
    have hb : y ≠ b := fun e => hy (e ▸ List.mem_cons_self ..)
    exact ih (fun m => hy (List.mem_cons_of_mem _ m)) _ ((List.mem_erase_of_ne hb).mpr h)

/-- ward triggers (702.21a: they counter, they don't target) are never purged -/
theorem ward_not_bad (tgt legal) (s : WG) (y : Nat × Nat) (hy : isWard y = true) : y ∉ annBad tgt legal s := by
  intro hm; simp only [annBad, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨w, ⟨_, _, hw⟩, e⟩ := hm; rw [e] at hw; rw [hw] at hy; cases hy

/-- announce them: illegal ones leave the stack (603.3d), the events of the rest join the game,
and everything logged is now announced -/
def annW (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (cc : CC) : CC :=
  let c := withEvs cc (annEvs tgt legal cc.c.ps.s)
  let st := dropAll c.c.ps.s.stack (annBad tgt legal cc.c.ps.s)
  let rs := annRecs tgt legal cc.c.ps.s
  -- older records are synced to the copies below the new triggers (those on top have no record yet)
  let old := syncE (dropAll st (rs.map (·.2.1))) cc.c.ps.s.etg
  { c with c := { c.c with ps := { c.c.ps with s := { c.c.ps.s with ann := cc.c.ps.s.plog.length, stack := st, etg := rs.reverse ++ old, efresh := cc.c.ps.s.efresh + (cc.c.ps.s.plog.length - cc.c.ps.s.ann) } } } }

theorem annW_ok (tgt legal) (cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (annW tgt legal cc).c ∧ Valid₆ (annW tgt legal cc).c.ps.s := by
  have r := withEvs_ok cc (annEvs tgt legal cc.c.ps.s) h h6
  have hnb : ∀ i, (i, 0) ∉ annBad tgt legal cc.c.ps.s := by
    intro i hm; simp only [annBad, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
    obtain ⟨w, ⟨_, ⟨_, hs⟩, _⟩, e⟩ := hm; rw [e] at hs; simp [isSpell] at hs
  refine ⟨⟨r.1.1, ⟨fun y hy hs => r.1.2.1.1 y (dropAll_sub _ _ y hy) hs, r.1.2.1.2.1, r.1.2.1.2.2⟩, r.1.2.2⟩, ?_⟩
  intro o ho hz
  exact dropAll_keep _ _ (hnb _) _ (r.2 o ho hz)

/-- one trigger round: collect what the events since `pre` triggered, then (117.5) SBAs and triggers -/
def fcRound (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) (pre cc : CC) : CC :=
  (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X (trigC R.abil pre.c.ps.s.g cc)

theorem fcRound_ok (R ctr cpy dest tgt legal X ap) (pre cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (fcRound R ctr cpy dest tgt legal X ap pre cc).c ∧ Valid₆ (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s :=
  have rt := trigC_ok R.abil pre.c.ps.s.g cc h h6
  cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n ap)) _ rt.1 rt.2

/-- 603.3d: the triggered abilities the window just put on the stack announce their targets, and
what that triggers (ward) is collected and put on the stack in a second round -/
def fcAgain (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) (cc : CC) : CC :=
  fcRound R ctr cpy dest tgt legal X ap cc (annW tgt legal cc)

/-- one accepted input: the move, its triggers, then (117.5) SBAs and triggers before anyone gets priority; 115.10 target events of a cast/activation join the move's events -/
def fcAct (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) (m : CMove) (cc : CC) : CC :=
  fcAgain R ctr cpy dest tgt legal X ap (fcRound R ctr cpy dest tgt legal X ap cc
    (annW tgt legal (withEvs (m.apply R ctr cpy dest tgt legal X cc) (tgtEvs tgt m cc (m.apply R ctr cpy dest tgt legal X cc)))))

/-- THEOREM (117.5): after every accepted input no state-based action applies and no
triggered ability is left waiting, so the player who now gets priority sees a settled game -/
theorem fcAct_settled (R ctr cpy dest tgt legal X ap m) (cc : CC) :
    Gm.applies (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g = false ∧
    (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.pend = [] :=
  game_window_ready R.abil R.table.n ap _

/-- 603.3d + 115.10 + 117.5: announce and collect until nothing new is logged. Each round announces
the triggered abilities logged since the last announcement (annW) and puts what those target events
trigger (ward) on the stack (fcAgain), which may log new triggers in turn. The fuel only cuts a chain
that never ends: a mandatory announce loop (each round logging new targeted triggers, 104.4b);
`CR.AnnRun.annLoop_stable` shows extra fuel changes nothing once a round logs nothing new. -/
def annLoop (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) : Nat → CC → CC
  | 0, cc => cc
  | k + 1, cc => if cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann then cc
      else annLoop R ctr cpy dest tgt legal X ap k (fcAgain R ctr cpy dest tgt legal X ap cc)

/-- rounds allowed per input before an announce chain counts as a mandatory loop -/
def annFuel : Nat := 1024

/-- any property every announce round keeps holds after the loop -/
theorem annLoop_ind (R ctr cpy dest tgt legal X ap) (P : CC → Prop)
    (h : ∀ cc, P cc → P (fcAgain R ctr cpy dest tgt legal X ap cc)) :
    ∀ (k : Nat) (cc : CC), P cc → P (annLoop R ctr cpy dest tgt legal X ap k cc)
  | 0, _, hp => hp
  | k + 1, cc, hp => by
    unfold annLoop; split
    · exact hp
    · exact annLoop_ind R ctr cpy dest tgt legal X ap P h k _ (h cc hp)

theorem fcAgain_ok (R ctr cpy dest tgt legal X ap) (cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (fcAgain R ctr cpy dest tgt legal X ap cc).c ∧ Valid₆ (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s :=
  have ra := annW_ok tgt legal cc h h6
  fcRound_ok R ctr cpy dest tgt legal X ap cc _ ra.1 ra.2

/-- 117.5 on entering a step: if a player is about to get priority, SBAs and triggers first -/
def settleC (R : Rules) (c : CS) : CS :=
  if c.ps.stepDone then c else (TMove.check R.table.n c.ps.active).apply R c

theorem settleC_ok (R : Rules) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (settleC R c) ∧ Valid₆ (settleC R c).ps.s := by
  unfold settleC; split
  · exact ⟨h, h6⟩
  · exact tplayT_ok R (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
      [.check R.table.n c.ps.active] c h h6

theorem settleC_prio (R : Rules) (c : CS) (h : PrioOK R.table.n c) : PrioOK R.table.n (settleC R c) := by
  unfold settleC; split
  · exact h
  · exact h

theorem settleC_settled (R : Rules) (c : CS) (hd : c.ps.stepDone = false) :
    Gm.applies (settleC R c).ps.s.g = false ∧ (settleC R c).ps.s.pend = [] := by
  unfold settleC; rw [if_neg (by simp [hd])]
  exact game_window_ready R.abil R.table.n c.ps.active _

/-! ## 305 land drops in the whole flow -/

theorem toBf_valid4 (s : WG) (o o0 : GO) (hz : o0.zone = .hand) (hmem : o0 ∈ s.g.objs) (hid0 : o0.p.id = o.p.id)
    (h2 : Valid₂ s.g) (h4 : Valid₄ s) : Valid₄ { s with g := toBf s.g o } := by

  intro x hx hs
  obtain ⟨y, hy, hid, hyz⟩ := h4 x hx hs
  refine ⟨y, ?_, hid, hyz⟩
  show y ∈ (toBf s.g o).objs
  unfold toBf
  apply survive _ _ _ _ hy
  intro e
  have hne : y ≠ o0 := by intro h; rw [h] at hyz; rw [hz] at hyz; cases hyz
  unfold Valid₂ at h2
  exact hne (inj_of_nodup _ h2 y o0 hy hmem (e.trans hid0.symm))

theorem toBf_valid5 (g : Game) (o : GO) (h5 : Valid₅ g) : Valid₅ (toBf g o) := by
  intro x hx
  unfold toBf at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h5 x hx
  · exact ⟨fun e => by simp at e, by simp⟩

theorem toBf_tokens (g : Game) (o : GO) (ht : TokensOnBf g) : TokensOnBf (toBf g o) := by
  intro x hx hxt
  unfold toBf at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact ht x hx hxt
  · rfl

theorem toBf_v6 (s : WG) (o : GO) (h6 : Valid₆ s) : Valid₆ { s with g := toBf s.g o } := by
  intro x hx hxz
  unfold toBf at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h6 x hx hxz
  · cases hxz

/-- 305.1: the land card goes hand -> battlefield as a new object; no stack, priority kept -/
def landC (R : Rules) (c : CS) (pl i : Nat) : CS :=
  match findHand c.ps.s.g pl i with
  | none => c
  | some o =>
    -- 302.6: the new permanent has not been under its controller's control since the turn began
    if R.isLand o.p.name then { c with ps := { c.ps with s := { c.ps.s with g := toBf c.ps.s.g { o with p := o.p.setF SB.Flag.sick } }, passes := 0 } }
    else c

theorem landC_ok (R : Rules) (c : CS) (pl i : Nat) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (landC R c pl i) ∧ Valid₆ (landC R c pl i).ps.s := by
  unfold landC; split
  · exact ⟨h, h6⟩
  · rename_i o ho
    have hm := find_mem _ _ _ ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    have hmem := hm.1; have hz := hm.2.1.2
    split
    · exact ⟨⟨freshMove c.ps.s.g.objs c.ps.s.g.fresh o.p.id _ rfl h.1.1 h.1.2,
        ⟨toBf_valid4 c.ps.s _ o hz hmem rfl h.1.2 h.2.1.1, toBf_valid5 _ _ h.2.1.2.1, h.2.1.2.2⟩,
        toBf_tokens _ _ h.2.2⟩, toBf_v6 c.ps.s _ h6⟩
    · exact ⟨h, h6⟩

theorem landC_prio (R : Rules) (c : CS) (pl i : Nat) (h : PrioOK R.table.n c) : PrioOK R.table.n (landC R c pl i) := by
  unfold landC; split
  · exact h
  · split
    · exact ⟨h.1, h.2.1, R.table.hn⟩
    · exact h

/-! ## 608.2g free casts not taken -/

/-- 608.2g: a granted cast not taken: the object goes where the granting instruction says
(701.57a discover: into the hand; `none` = it stays), if it is still in a zone a spell can be
cast from; only non-stack, non-battlefield, in-game destinations -/
def dropOne (g : Game) (f : Nat × Nat × Option Zone) : Game :=
  match f.2.2 with
  | none => g
  | some z =>
    if z = .stack ∨ z = .battlefield ∨ z = .outside then g else
    match g.objs.find? (fun o => o.p.id == f.2.1 && o.zone != .stack && o.zone != .battlefield) with
    | none => g
    | some o => moveTo g o z

/-- the free-cast window closes: every permission not used ends (fallbacks applied) -/
def dropG (g : Game) : Game := { g.fcast.foldl dropOne g with fcast := [] }

def dropC (c : CS) : CS := { c with ps := { c.ps with s := { c.ps.s with g := dropG c.ps.s.g } } }

theorem dropOne_inv (s : WG) (f : Nat × Nat × Option Zone) (h12 : Valid12 s.g) (hw : WinOK s) (ht : TokensOnBf s.g)
    (h6 : Valid₆ s) :
    Valid12 (dropOne s.g f) ∧ WinOK { s with g := dropOne s.g f } ∧ TokensOnBf (dropOne s.g f) ∧
      Valid₆ { s with g := dropOne s.g f } := by
  unfold dropOne; split
  · exact ⟨h12, hw, ht, h6⟩
  · rename_i z _
    split
    · exact ⟨h12, hw, ht, h6⟩
    · rename_i hz
      simp only [not_or] at hz
      split
      · exact ⟨h12, hw, ht, h6⟩
      · rename_i o ho
        have hm := find_mem _ _ _ ho
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm
        obtain ⟨hmem, ⟨_, hzs⟩, hzb⟩ := hm
        have htok : o.token = false := by
          cases e : o.token
          · rfl
          · exact absurd (ht o hmem e) hzb
        refine ⟨moveTo_valid _ _ _ h12, ⟨?_, ?_, hw.2.2⟩, ?_, ?_⟩
        · intro x hx hs
          obtain ⟨y, hy, hid, hyz⟩ := hw.1 x hx hs
          refine ⟨y, ?_, hid, hyz⟩
          show y ∈ (moveTo s.g o z).objs
          unfold moveTo
          apply survive _ _ _ _ hy
          intro e
          have hne : y ≠ o := by intro h; rw [h] at hyz; exact hzs hyz
          exact hne (inj_of_nodup _ h12.2 y o hy hmem e)
        · intro x hx
          unfold moveTo at hx
          simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
          rcases hx with ⟨hx, _⟩ | rfl
          · exact hw.2.1 x hx
          · exact ⟨fun _ => htok, hz.2.2⟩
        · intro x hx hxt
          unfold moveTo at hx
          simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
          rcases hx with ⟨hx, _⟩ | rfl
          · exact ht x hx hxt
          · simp [htok] at hxt
        · intro x hx hxz
          unfold moveTo at hx
          simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
          rcases hx with ⟨hx, _⟩ | rfl
          · exact h6 x hx hxz
          · exact absurd hxz hz.1

theorem dropFold_inv : ∀ (fs : List (Nat × Nat × Option Zone)) (s : WG), Valid12 s.g → WinOK s → TokensOnBf s.g → Valid₆ s →
    Valid12 (fs.foldl dropOne s.g) ∧ WinOK { s with g := fs.foldl dropOne s.g } ∧ TokensOnBf (fs.foldl dropOne s.g) ∧
      Valid₆ { s with g := fs.foldl dropOne s.g }
  | [], _, h12, hw, ht, h6 => ⟨h12, hw, ht, h6⟩
  | f :: fs, s, h12, hw, ht, h6 =>
    have r := dropOne_inv s f h12 hw ht h6
    dropFold_inv fs { s with g := dropOne s.g f } r.1 r.2.1 r.2.2.1 r.2.2.2

theorem dropC_ok (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) : Inv (dropC c) ∧ Valid₆ (dropC c).ps.s := by
  have r := dropFold_inv c.ps.s.g.fcast c.ps.s h.1 h.2.1 h.2.2 h6
  exact ⟨⟨⟨r.1.1, r.1.2⟩, ⟨r.2.1.1, fun o ho => r.2.1.2.1 o ho, r.2.1.2.2⟩, r.2.2.1⟩, fun o ho => r.2.2.2 o ho⟩

theorem dropC_prio (n : Nat) (c : CS) (h : PrioOK n c) : PrioOK n (dropC c) := h

/-- THEOREM (608.2g): when the window closes no free-cast permission is left -/
theorem dropC_fcast (c : CS) : (dropC c).ps.s.g.fcast = [] := rfl

/-- 305.2: one land per turn, plus one more for each extra drop granted by permanents the
player controls (e.g. "you may play an additional land on each of your turns") -/
def landsAllowed (R : Rules) (g : Game) (pl : Nat) : Nat :=
  1 + R.extraP pl + ((g.objs.filter fun o => onBf o && o.p.ctrl == pl).map fun o => R.extraLands o.p.name).sum

def mayLandF (R : Rules) (s : FC) (i : Nat) : Bool :=
  (s.pos.step == .main1 || s.pos.step == .main2) && s.cc.c.ps.holder == s.pos.active &&
  s.cc.c.ps.s.stack.isEmpty && decide (s.drops < landsAllowed R s.cc.c.ps.s.g s.pos.active) &&
  (findHand s.cc.c.ps.s.g s.pos.active i).any (fun o => R.isLand o.p.name)

/-! ## 514.1 cleanup: discard down to maximum hand size (402.2) -/

/-- 701.9a: pl discards card i from their own hand (a new object in the graveyard, 400.7) -/
def disc1 (pl i : Nat) : EffI := .first (fun o => o.p.id == i && isZ .hand pl o) .graveyard

/-- 514.1: pl discards the chosen cards, one by one, only while over the maximum
(choices past the maximum, or not in pl's hand, are ignored) -/
def discardTo (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : Game :=
  ids.foldl (fun g i => if overMax R g pl then (disc1 pl i).run g else g) g

/-- 514.1 then 514.2: the discard; once the hand is down to the maximum, damage is removed and
"until end of turn" effects end (cleanupG). While still over the maximum, nothing else happens. -/
def discG (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : Game :=
  let g1 := discardTo R pl ids g
  if overMax R g1 pl then g1 else cleanupG g1

/-- 514.1: the cleanup step cannot end while the active player is over maximum hand size -/
def holdC (R : Rules) (s : FC) : Bool := s.pos.step == .cleanup && overMax R s.cc.c.ps.s.g s.pos.active

/-- 514.1 + 514.3a: the active player's discard, then SBAs/triggers (117.5); if anything went
on the stack players get priority and another cleanup step follows -/
def discStep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) : FIn → FC
  | .discard ids =>
    let ap := s.pos.active
    let c1 : CS := { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := discG R ap ids s.cc.c.ps.s.g } } }
    let cc2 := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X { s.cc with c := c1 }
    let quiet := cc2.c.ps.s.stack.isEmpty
    { s with cc := { cc2 with c := { cc2.c with ps := { cc2.c.ps with stepDone := quiet, passes := 0 } } }, again := !quiet }
  | _ => s

def DQ (s : WG) : Prop := Valid12 s.g ∧ WinOK s ∧ TokensOnBf s.g ∧ Valid₆ s

theorem firstTo_cases (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) r, firstTo q z f l = some r →
    ∀ x ∈ r.1, x ∈ l ∨ (x.zone = z ∧ ∃ o ∈ l, q o = true ∧ x.token = o.token)
  | [], _, h => by simp [firstTo] at h
  | o :: os, r, h => by
    intro x hx
    unfold firstTo at h
    split at h
    · rename_i hq
      cases h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr ⟨rfl, o, List.mem_cons_self .., hq, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hx)
    · cases hd : firstTo q z f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl (List.mem_cons_self ..)
        · rcases firstTo_cases q z f os r' hd x hx with h1 | ⟨h1, o', ho', h2, h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨h1, o', List.mem_cons_of_mem _ ho', h2, h3⟩

theorem disc1_ok (pl i : Nat) (s : WG) (h : DQ s) : DQ { s with g := (disc1 pl i).run s.g } := by
  have t2 := effOf_T2 (fun _ => disc1 pl i) (0, 0) s ⟨h.1, h.2.1⟩
  refine ⟨t2.1, t2.2, ?_, ?_⟩
  · intro x hx ht
    simp only [disc1, EffI.run, if_neg (by decide : ¬ (Zone.graveyard = Zone.stack ∨ Zone.graveyard = Zone.outside)), moveFirst] at hx
    split at hx
    · exact h.2.2.1 x hx ht
    · rename_i r hr
      rcases firstTo_cases _ _ _ _ r hr x hx with h1 | ⟨_, o, ho, hq, htk⟩
      · exact h.2.2.1 x h1 ht
      · simp only [nbf, show (Zone.graveyard == Zone.battlefield) = false from rfl, Bool.false_and,
          Bool.not_false, Bool.true_and] at hq
        simp only [Bool.and_eq_true, isZ, beq_iff_eq] at hq
        have := h.2.2.1 o ho (htk ▸ ht); rw [hq.2.2.1] at this; cases this
  · intro x hx hz
    simp only [disc1, EffI.run, if_neg (by decide : ¬ (Zone.graveyard = Zone.stack ∨ Zone.graveyard = Zone.outside)), moveFirst] at hx
    split at hx
    · exact h.2.2.2 x hx hz
    · rename_i r hr
      rcases firstTo_cases _ _ _ _ r hr x hx with h1 | ⟨h1, _⟩
      · exact h.2.2.2 x h1 hz
      · rw [h1] at hz; cases hz

theorem discardTo_ok (R : Rules) (pl : Nat) : ∀ (ids : List Nat) (s : WG), DQ s → DQ { s with g := discardTo R pl ids s.g }
  | [], _, h => h
  | i :: is, s, h => by
    unfold discardTo; simp only [List.foldl_cons]
    have h1 : DQ { s with g := if overMax R s.g pl then (disc1 pl i).run s.g else s.g } := by
      split
      · exact disc1_ok pl i s h
      · exact h
    exact discardTo_ok R pl is _ h1

theorem discG_ok (R : Rules) (pl : Nat) (ids : List Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (discG R pl ids c.ps.s.g) c) ∧ Valid₆ (setGame (discG R pl ids c.ps.s.g) c).ps.s := by
  have d := discardTo_ok R pl ids c.ps.s ⟨h.1, h.2.1, h.2.2, h6⟩
  have i1 : Inv (setGame (discardTo R pl ids c.ps.s.g) c) := ⟨d.1, d.2.1, d.2.2.1⟩
  unfold discG; dsimp only; split
  · exact ⟨i1, d.2.2.2⟩
  · exact ⟨editG_inv _ cleanup_pure _ i1, editG_v6 _ cleanup_pure (setGame (discardTo R pl ids c.ps.s.g) c) d.2.2.2⟩

theorem discStep_ok (R ctr cpy dest tgt legal X) (s : FC) (i : FIn)
    (h : Inv s.cc.c ∧ Valid₆ s.cc.c.ps.s ∧ CombatOK s.cc) :
    Inv (discStep R ctr cpy dest tgt legal X s i).cc.c ∧ Valid₆ (discStep R ctr cpy dest tgt legal X s i).cc.c.ps.s ∧
      CombatOK (discStep R ctr cpy dest tgt legal X s i).cc := by
  unfold discStep; split
  · rename_i ids
    have d := discG_ok R s.pos.active ids s.cc.c h.1 h.2.1
    have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
      { s.cc with c := { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := discG R s.pos.active ids s.cc.c.ps.s.g } } } }
      d.1 d.2
    exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
  · exact h

theorem discStep_prio (R ctr cpy dest tgt legal X) (s : FC) (i : FIn) (h : PrioOK R.table.n s.cc.c) :
    PrioOK R.table.n (discStep R ctr cpy dest tgt legal X s i).cc.c := by
  unfold discStep; split
  · rename_i ids
    have := cmove_prio R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
      { s.cc with c := { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := discG R s.pos.active ids s.cc.c.ps.s.g } } } } h
    exact ⟨this.1, this.2.1, R.table.hn⟩
  · exact h

/-- 500.4: when a step or phase ends, unused mana empties from every pool -/
def emptyPools (ps : List Mana) : List Mana := ps.map (fun _ => {})

/-- 104.3a: player pl concedes: they lose the game (it takes effect at once, 104.3a; the
usual leave-the-game handling of 800.4a follows like any loss) -/
def concedeG (g : Game) (pl : Nat) : Game :=
  { g with pls := g.pls.mapIdx (fun k p => if k = pl then { p with lost := true } else p) }

/-- 601.2b/c/f: the announced choices are legal: an existing mode, X only if the cost has {X}, the
number of targets the mode needs, every target legal now -/
def choiceOK (R : Rules) (g : Game) (legal : Game → Tgt → Bool) (src nm md x : Nat) (tg : List Tgt) : Bool :=
  decide (md < R.modes nm) && (R.xs nm != 0 || x == 0) && tg.length == R.ntg nm md && tg.all (legalG legal g src)

/-- 601.2b: an alternative cost the card offers (at most one: it is a single choice), additional
costs the card offers, each chosen at most once -/
def costChoiceOK (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) : Bool :=
  (match alt with | some j => decide (j < (R.alts nm).length) | none => true) &&
  adds.all (fun j => decide (j < (R.adds nm).length)) && adds.Nodup

/-- 601.2d: a spell that divides an amount (Rules.divs, 0 = none) needs a legal division over its
targets; one that doesn't divides nothing -/
def divChoiceOK (R : Rules) (nm md : Nat) (tg : List Tgt) (dv : List Nat) : Bool :=
  if R.divs nm md == 0 then dv.isEmpty else Divide.divOK (R.divs nm md) tg.length dv

def costPlus (a b : Cost) : Cost :=
  { colored := ⟨a.colored.w + b.colored.w, a.colored.u + b.colored.u, a.colored.b + b.colored.b,
                a.colored.r + b.colored.r, a.colored.g + b.colored.g, a.colored.c + b.colored.c⟩,
    generic := a.generic + b.generic }

/-- 601.2f: the base (mana cost or the chosen alternative cost) plus every chosen additional cost -/
def costA (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) : Nat → Cost :=
  fun n => if n = nm then
      adds.foldl (fun c j => costPlus c ((R.adds nm).getD j { colored := {}, generic := 0 }))
        (match alt with | some j => (R.alts nm).getD j (R.cost n) | none => R.cost n)
    else R.cost n

/-- 601.2f + 107.3: the total cost with X = x (each {X} adds x generic) -/
def costX (R : Rules) (nm x : Nat) : Nat → Cost :=
  fun n => if n = nm then { R.cost n with generic := (R.cost n).generic + x * R.xs n } else R.cost n

/-! ## 608.2g casting during a resolution: who casts, what it costs -/

/-- the caster of a castC input: the player an effect lets cast object i now, else the priority holder -/
def castPl (g : Game) (holder i : Nat) : Nat :=
  match g.fcast.find? (fun f => f.2.1 == i) with
  | some f => f.1
  | none => holder

def zeroCost : Cost := { colored := {}, generic := 0 }

/-- 118.9 + 601.2f: "without paying its mana cost" is an alternative cost of nothing; additional
costs chosen are still added (118.9d) -/
def costFree (R : Rules) (nm : Nat) (adds : List Nat) : Nat → Cost :=
  fun n => if n = nm then adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) zeroCost else R.cost n

/-- the cost rule of a castC input: free cast (608.2g) or the normal total cost (601.2f) -/
def costCast (R : Rules) (fr : Bool) (nm : Nat) (alt : Option Nat) (adds : List Nat) : Nat → Cost :=
  if fr then costFree R nm adds else costA R nm alt adds

/-- 118.9a: a free cast already uses its one alternative cost; 107.3b: X is 0 -/
def freeChoiceOK (fr : Bool) (x : Nat) (alt : Option Nat) : Bool := !fr || (alt.isNone && x == 0)

/-- 601.2b: a spell cast with recorded choices resolves with the effect of its mode and X -/
def effChosen (R : Rules) (chs : List (Nat × (Nat × Nat × List Tgt))) (kicks : List (Nat × List Nat)) (k : Nat × Nat)
    (dvs : List (Nat × List Nat) := []) : EffI :=
  if k.2 = 0 then match chs.lookup k.1 with
    | some c => match dvs.lookup k.1 with
      | some d => if d.isEmpty then R.effMX k c.1 c.2.1 ((kicks.lookup k.1).getD [])
                  else R.effDv k c.1 c.2.1 ((kicks.lookup k.1).getD []) d
      | none => R.effMX k c.1 c.2.1 ((kicks.lookup k.1).getD [])
    | none => R.eff k
  else R.eff k

/-- 601.2c: its targets are the ones chosen when it was cast -/
def tgtC (s : FC) (tgt : (Nat × Nat) → List Tgt) (k : Nat × Nat) : List Tgt :=
  if k.2 = 0 then match s.chs.lookup k.1 with
    | some c => c.2.2
    | none => tgt k
  else tgt k

/-- 103.8a: in a two-player game the starting player skips the draw of their first turn (the
draw step's draw is replaced by nothing on turn 1) -/
def skipX (R : Rules) (s : FC) (X : RCtx) : RCtx :=
  if s.turnNo = 1 ∧ R.table.n = 2 then { X with drawR := fun _ _ => some (.prims 0 []) } else X

/-- 702.85a: a cascade trigger (isCasc key) resolves as the engine's cascade; every other entry
by the card data (with the loop context) -/
def effLoop (s : FC) (R : Rules) (k : Nat × Nat) : EffI :=
  if isCasc k = true then Dig.cascLoop R s.cc.c.ps.s.g s.chs k.1 else R.effCtx s.pos.active R.table.n k (effChosen R s.chs s.kicks k s.dvs)

def rulesC (s : FC) (R : Rules) : Rules := { R with eff := effLoop s R }
def castR (s : FC) (R : Rules) (nm x : Nat) : Rules := { rulesC s R with cost := costX R nm x }

/-- 601.2a: a spell is cast when a card or copy moves to the stack from another zone -/
def isCastEv : Event → Bool
  | .zone _ _ fr .stack => fr != .stack
  | _ => false

def castCount (g : Game) : Nat := (g.evs.filter isCastEv).length

/-- spells the active player `ap` cast with input `mv` (events it added) -/
def newCasts (ap : Nat) (mv : Move) (g g' : Game) : Nat :=
  match mv with
  | .cast pl _ => if pl = ap then castCount g' - castCount g else 0
  | _ => 0

/-- 502.2 with reword 58: the day/night check as a new turn begins. `pl` was the previous
turn's active player and cast `n` spells in it. If it is neither day nor night, nothing; if
that player has left the game, skip (reword 58); otherwise literal 502.2. On the first turn
there is no previous turn and the check never runs (the loop only calls it when a turn ends). -/
def dnTurn (g : Game) (pl n : Nat) (dn : Option CR.DayNightPrev.DN) : Option CR.DayNightPrev.DN :=
  if (g.pls[pl]?).any (fun x => !x.lost) then dn.map (fun d => CR.DayNightPrev.check d [⟨pl, n⟩]) else dn

/-- 603.3b: pl's ordering choice; only abilities whose source pl controls are affected -/
def setOrd (g : Game) (pl : Nat) (rk : List ((Nat × Nat) × Nat)) (ch : List (Nat × Nat) := []) : Game :=
  { g with tord := (fun k => match rk.lookup k with
      | some r => if g.objs.any (fun o => o.p.id == k.1 && o.p.ctrl == pl) then r else g.tord k
      | none => g.tord k),
           picks := fun q => if q.1 = pl then ((ch.lookup q.2).getD (g.picks q)) else g.picks q }   -- 608.2d: pl's picks for choices (own only)

theorem ordC_ok (c : CS) (pl : Nat) (rk) (ch : List (Nat × Nat)) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (setOrd c.ps.s.g pl rk ch) c) ∧ Valid₆ (setGame (setOrd c.ps.s.g pl rk ch) c).ps.s :=
  ⟨setGame_inv _ c h rfl rfl rfl, v6_of_back c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h6⟩

theorem concedeC_ok (c : CS) (pl : Nat) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (concedeG c.ps.s.g pl) c) ∧ Valid₆ (setGame (concedeG c.ps.s.g pl) c).ps.s :=
  ⟨setGame_inv _ c h rfl rfl rfl, v6_of_back c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h6⟩

/-- 602.5b: activating ability k of object src again would exceed its per-turn limit -/
def actBlocked (R : Rules) (s : FC) : Move → Bool
  | .act _ src k _ =>
    match findBf s.cc.c.ps.s.g src with
    | some o => match (R.abG o (R.ab o.p.name))[k]? with
      | some ab => match ab.perTurn with
        | some n => decide (n ≤ (s.acts.filter (· == (src, k))).length)
        | none => false
      | none => false
    | none => false
  | _ => false

/-- 602.2b -> 601.2c: an activation whose chosen targets (tgt) fail the loop's target rule, source
= the ability's object, is illegal (727: nothing happens) -/
def actTgtBad (legal : Game → Tgt → Bool) (tgt : (Nat × Nat) → List Tgt) (g : Game) : Move → Bool
  | .act _ src k _ => !(tgt (src, 2 * k + 1)).all (legalG legal g src)
  | _ => false

/-- 602.2b -> 601.2c: the targets an activation input chose (tg), else the default choice -/
def actTg (tgt : (Nat × Nat) → List Tgt) (tg : Option (List Tgt)) : (Nat × Nat) → List Tgt :=
  match tg with
  | some ts => fun _ => ts
  | none => tgt

/-- 113.7a/601.2c: an activation's record (fresh entry id, its stack key, its targets) goes in
before the move; if nothing was put, the next sync drops it (it is the newest of its key) -/
def preAct (s : FC) (ts : (Nat × Nat) → List Tgt) : Move → FC
  | .act _ src k _ =>
    let w := s.cc.c.ps.s
    { s with cc := { s.cc with c := { s.cc.c with ps := { s.cc.c.ps with s := { w with
        etg := (w.efresh, (src, 2 * k + 1), ts (src, 2 * k + 1)) :: syncE w.stack w.etg, efresh := w.efresh + 1 } } } } }
  | _ => s

/-- 603.3d: record pl's target choices for their own future triggers (log index not yet reached) -/
def setTch (c : CS) (pl : Nat) (tc : List (Nat × List Tgt)) : CS :=
  { c with ps := { c.ps with s := { c.ps.s with tch :=
      (tc.filter (fun x => c.ps.s.plog.length ≤ x.1)).map (fun x => (x.1, pl, x.2)) ++ c.ps.s.tch } } }

/-- record an activation that happened (the stack grew) -/
def recAct (s r : FC) : Move → List (Nat × Nat)
  | .act _ src k _ => if s.cc.c.ps.s.stack.length < r.cc.c.ps.s.stack.length then (src, k) :: s.acts else s.acts
  | _ => s.acts

def fcstep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)
    (s : FC) (i : FIn) : FC :=
  let ap := s.pos.active
  let dp := (ap + 1) % R.table.n
  let cm := fun (m : CMove) => { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X ap m s.cc }
  if s.cc.c.ps.stepDone then
    if holdC R s then discStep R ctr cpy dest tgt legal X s i else
    let f := advStepX R (skipX R s X) a (fsOf s)
    -- 506.1: a new combat starts with no attackers, blocks or damage steps; 506.4/508.4: outside the
    -- combat steps nothing is attacking (joins made there are used up, never carried into combat)
    let cc0 := if f.pos.step = .attackers || f.pos.step = .blockers || f.pos.step = .damage || f.pos.step = .endCombat then s.cc
      else { c := s.cc.c, prot := s.cc.prot, joined := s.cc.c.ps.s.g.joinAtk.length }
    { pos := f.pos, again := f.again, cc := prune { cc0 with c := settleC R { s.cc.c with ps := f.ps, pools := emptyPools s.cc.c.pools } },
      drops := if f.pos.step = .untap then 0 else s.drops,
      casts := if f.pos.step = .untap then 0 else s.casts,
      acts := if f.pos.step = .untap then [] else s.acts,
      dn := if f.pos.step = .untap then dnTurn s.cc.c.ps.s.g s.pos.active s.casts s.dn else s.dn,
      turnNo := if f.pos.step = .untap then s.turnNo + 1 else s.turnNo }       -- 305.2: the count starts over each turn
  else match i with
    | .m mv tg =>
      if actBlocked R s mv || actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g mv then s else                                                -- 602.5b
      let s1 := preAct s (actTg (tgtC s tgt) tg) mv
      let r := { s1 with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X ap (.t (.base mv)) s1.cc }; { r with casts := s.casts + newCasts ap mv s.cc.c.ps.s.g r.cc.c.ps.s.g, acts := recAct s r mv }
    | .attack as => if s.pos.step = .attackers then cm (.attackAt ap as) else s      -- 508.1
    | .block B => if s.pos.step = .blockers then cm (.block dp B) else s              -- 509.1
    | .fight asg => if s.pos.step = .damage then cm (.fight dp asg) else s            -- 510
    | .land i =>                                                                      -- 305.1
      if mayLandF R s i then
        { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                         { s.cc with c := landC R s.cc.c ap i },
                 drops := s.drops + 1 }
      else s
    | .band bs => if s.pos.step = .attackers then cm (.band ap bs) else s            -- 702.22c
    | .discard _ => s                                                               -- only in cleanup (514.1)
    | .concede pl =>                                                                  -- 104.3a
      { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (concedeG s.cc.c.ps.s.g pl) s.cc.c } }
    | .order pl rk tc ch =>                                                          -- 603.3b, 603.3d, 608.2d
      { s with cc := (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setTch (setGame (setOrd s.cc.c.ps.s.g pl rk ch) s.cc.c) pl tc } }
    | .castC i md x tg alt adds dv =>                                                -- 601.2, 608.2g
      match findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i with
      | none => s
      | some o =>
        if choiceOK R s.cc.c.ps.s.g legal o.p.id o.p.name md x tg && costChoiceOK R o.p.name alt adds && divChoiceOK R o.p.name md tg dv &&
            freeChoiceOK (freeFor s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) x alt then
          let R := { R with cost := costCast R (freeFor s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) o.p.name alt adds }
          let ok := (Gm.cast (costX R o.p.name x) R.sorc R.main s.cc.c (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i).ps.s.g.fresh != s.cc.c.ps.s.g.fresh
          { s with cc := fcAct (castR s R o.p.name x) ctr cpy dest (tgtC { s with chs := (s.cc.c.ps.s.g.fresh, (md, x, tg)) :: s.chs } tgt) legal X ap (.t (.base (.cast (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i))) s.cc,
                   chs := if ok then (s.cc.c.ps.s.g.fresh, (md, x, tg)) :: s.chs else s.chs,
                   kicks := if ok then (s.cc.c.ps.s.g.fresh, adds) :: s.kicks else s.kicks,
                   dvs := if ok then (s.cc.c.ps.s.g.fresh, dv) :: s.dvs else s.dvs,
                   casts := if ok && castPl s.cc.c.ps.s.g s.cc.c.ps.holder i == ap then s.casts + 1 else s.casts }
        else s
    | .protect who b pl => cm (.protect who b pl)                                           -- 310.9a

def fcrun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (fcstep R ctr cpy dest tgt legal X a) s

def FCOK (s : FC) : Prop := Inv s.cc.c ∧ Valid₆ s.cc.c.ps.s ∧ CombatOK s.cc

theorem fcstep_ok (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCOK s) :
    FCOK (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), FCOK { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } := fun R' tg' m =>
    have r := cmove_ok R' ctr cpy dest tg' legal X m s.cc h.1 h.2.1
    have rw := withEvs_ok _ (tgtEvs tg' m s.cc (m.apply R' ctr cpy dest tg' legal X s.cc)) r.1 r.2
    have ra := annW_ok tg' legal _ rw.1 rw.2
    have r2 := fcRound_ok R' ctr cpy dest tg' legal X s.pos.active s.cc _ ra.1 ra.2
    have ra2 := annW_ok tg' legal _ r2.1 r2.2
    have r3 := fcRound_ok R' ctr cpy dest tg' legal X s.pos.active _ _ ra2.1 ra2.2
    ⟨r3.1, r3.2, cmove_combat R' ctr cpy dest tg' legal X _ _⟩
  have hcm' : ∀ (s1 : FC), FCOK s1 → ∀ (R' : Rules) tg' (m : CMove), FCOK { s1 with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s1.cc } := fun s1 h1 R' tg' m =>
    have r := cmove_ok R' ctr cpy dest tg' legal X m s1.cc h1.1 h1.2.1
    have rw := withEvs_ok _ (tgtEvs tg' m s1.cc (m.apply R' ctr cpy dest tg' legal X s1.cc)) r.1 r.2
    have ra := annW_ok tg' legal _ rw.1 rw.2
    have r2 := fcRound_ok R' ctr cpy dest tg' legal X s.pos.active s1.cc _ ra.1 ra.2
    have ra2 := annW_ok tg' legal _ r2.1 r2.2
    have r3 := fcRound_ok R' ctr cpy dest tg' legal X s.pos.active _ _ ra2.1 ra2.2
    ⟨r3.1, r3.2, cmove_combat R' ctr cpy dest tg' legal X _ _⟩
  unfold fcstep; dsimp only
  split
  · split
    · exact discStep_ok R ctr cpy dest tgt legal X s i h
    · have e := entW_ok R (skipX R s X)
        (pnext R a (fsOf s)) s.cc.c h.1 h.2.1
      have e' : Inv { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPools s.cc.c.pools } ∧
          Valid₆ ({ s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPools s.cc.c.pools } : CS).ps.s := by
        unfold advStepX; dsimp only
        by_cases hk : R.skips (pnext R a (fsOf s)) = true
        · simp only [hk, ite_true]; exact ⟨h.1, h.2.1⟩
        · simp only [hk]; exact e
      have e2 := settleC_ok R _ e'.1 e'.2
      exact ⟨e2.1, e2.2, prune_ok _⟩
  · split
    · split
      · exact h
      · rename_i mv tg _
        have h1 : FCOK (preAct s (actTg (tgtC s tgt) tg) mv) := by
          unfold preAct; split
          · exact ⟨h.1, h.2.1, h.2.2⟩
          · exact h
        exact hcm' _ h1 _ _ _
    · split; exact hcm _ _ _; exact h
    · split; exact hcm _ _ _; exact h
    · split; exact hcm _ _ _; exact h
    · rename_i j
      split
      · have l := landC_ok R s.cc.c s.pos.active j h.1 h.2.1
        have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
          { s.cc with c := landC R s.cc.c s.pos.active j } l.1 l.2
        exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
      · exact h
    · split; exact hcm _ _ _; exact h
    · exact h
    · rename_i pl
      have l := concedeC_ok s.cc.c pl h.1 h.2.1
      have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
        { s.cc with c := setGame (concedeG s.cc.c.ps.s.g pl) s.cc.c } l.1 l.2
      exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
    · rename_i pl rk tc ch
      have l := ordC_ok s.cc.c pl rk ch h.1 h.2.1
      have r := cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n s.pos.active))
        { s.cc with c := setTch (setGame (setOrd s.cc.c.ps.s.g pl rk ch) s.cc.c) pl tc } l.1 l.2
      exact ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X _ _⟩
    · split
      · exact h
      · split
        · exact hcm _ _ _
        · exact h
    · exact hcm _ _ _

/-- THEOREM: whole games in the rules' turn order — real casting/activation, priority,
resolution, and combat declared at its own steps (attackers 508, blockers 509, damage 510
with first/double strike) — never reach an invalid state. -/
theorem fcrun_ok (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCOK (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => fcrun_ok R ctr cpy dest tgt legal X a is _ (fcstep_ok R ctr cpy dest tgt legal X a s i h)

theorem advance_active_lt (n : Nat) (hn : 0 < n) (a : Bool) (p : TurnPos) (h : p.active < n) :
    (advance n a p).active < n := by
  unfold advance; split
  · split <;> exact h
  · split <;> exact h
  · split
    · exact h
    · exact Nat.mod_lt _ hn

theorem nextSeat_lt (n : Nat) (hn : 0 < n) (g : Game) (cur : Nat) : nextSeat n g cur < n := by
  unfold nextSeat; split <;> exact Nat.mod_lt _ hn

theorem advanceG_active_lt (n : Nat) (hn : 0 < n) (g : Game) (a : Bool) (p : TurnPos) (h : p.active < n) :
    (advanceG n g a p).active < n := by
  unfold advanceG; dsimp only; split
  · exact nextSeat_lt n hn g p.active
  · exact advance_active_lt n hn a p h

/-- THEOREM (800.4a): a new turn never goes to a player who has left while anyone is still in -/
theorem advanceG_in (n : Nat) (g : Game) (a : Bool) (p : TurnPos) (hu : (advanceG n g a p).step = .untap)
    (h : ∃ k, k < n ∧ (g.pls[(p.active + 1 + k) % n]?).any (fun x => !x.lost) = true) :
    (g.pls[(advanceG n g a p).active]?).any (fun x => !x.lost) = true := by
  have hs : (advance n a p).step = .untap := by unfold advanceG at hu; dsimp only at hu; split at hu <;> simpa using hu
  simp only [advanceG, hs, ite_true]
  unfold nextSeat
  cases hf : (List.range n).find? (fun k => (g.pls[(p.active + 1 + k) % n]?).any (fun x => !x.lost)) with
  | some k => have h2 := List.find?_some hf; simp only [hf]; exact h2
  | none =>
    obtain ⟨k, hk, hi⟩ := h
    have := List.find?_eq_none.mp hf k (List.mem_range.mpr hk); simp_all

def FCPrio (n : Nat) (s : FC) : Prop := PrioOK n s.cc.c ∧ s.pos.active < n

theorem fcstep_prio (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCPrio R.table.n s) :
    FCPrio R.table.n (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hn := R.table.hn
  have hcm : ∀ (R' : Rules) tg' (m : CMove), R'.table.n = R.table.n →
      FCPrio R.table.n { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } := by
    intro R' tg' m hT
    have h1 : PrioOK R'.table.n s.cc.c := by rw [hT]; exact h.1
    have := cmove_prio R' ctr cpy dest tg' legal X (.t (.check R'.table.n s.pos.active)) _
      (cmove_prio R' ctr cpy dest tg' legal X (.t (.check R'.table.n s.pos.active)) _ (cmove_prio R' ctr cpy dest tg' legal X m s.cc h1))
    rw [hT] at this; exact ⟨this, h.2⟩
  have hcmA : ∀ (mv : Move) tg (R' : Rules) tg' (m : CMove), R'.table.n = R.table.n →
      FCPrio R.table.n { preAct s tg mv with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m (preAct s tg mv).cc } := by
    intro mv tg R' tg' m hT
    have hs : (preAct s tg mv).cc.c.ps = { s.cc.c.ps with s := (preAct s tg mv).cc.c.ps.s } ∧ (preAct s tg mv).pos = s.pos := by
      unfold preAct; split <;> exact ⟨rfl, rfl⟩
    have h1 : PrioOK R'.table.n (preAct s tg mv).cc.c := by
      rw [hT]; unfold preAct; split
      · exact h.1
      · exact h.1
    have := cmove_prio R' ctr cpy dest tg' legal X (.t (.check R'.table.n s.pos.active)) _
      (cmove_prio R' ctr cpy dest tg' legal X (.t (.check R'.table.n s.pos.active)) _ (cmove_prio R' ctr cpy dest tg' legal X m _ h1))
    rw [hT] at this; exact ⟨this, hs.2 ▸ h.2⟩
  unfold fcstep; dsimp only
  split
  · split
    · refine ⟨discStep_prio R ctr cpy dest tgt legal X s i h.1, ?_⟩
      unfold discStep; split <;> exact h.2
    · have hp : (pnext R a (fsOf s)).active < R.table.n := by
        unfold pnext; split
        · exact h.2
        · split
          · split
            · assumption
            · exact advanceG_active_lt _ hn _ _ _ h.2
          · exact advanceG_active_lt _ hn _ _ _ h.2
      have h1 : PrioOK R.table.n { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPools s.cc.c.pools } := by
        unfold advStepX; dsimp only
        by_cases hk : R.skips (pnext R a (fsOf s)) = true
        · simp only [hk, ite_true]; exact ⟨hp, hp, hn⟩
        · simp only [hk]; exact ⟨hp, hp, hn⟩
      refine ⟨settleC_prio R _ h1, ?_⟩
      unfold advStepX; dsimp only
      by_cases hk : R.skips (pnext R a (fsOf s)) = true
      · simp only [hk, ite_true]; exact hp
      · simp only [hk]; exact hp
  · split
    · split
      · exact h
      · exact hcmA _ _ _ _ _ rfl
    · split; exact hcm _ _ _ rfl; exact h
    · split; exact hcm _ _ _ rfl; exact h
    · split; exact hcm _ _ _ rfl; exact h
    · rename_i j
      split
      · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ (landC_prio R s.cc.c s.pos.active j h.1), h.2⟩
      · exact h
    · split; exact hcm _ _ _ rfl; exact h
    · exact h
    · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ h.1, h.2⟩
    · exact ⟨cmove_prio R ctr cpy dest tgt legal X _ _ h.1, h.2⟩
    · split
      · exact h
      · split
        · exact hcm _ _ _ rfl
        · exact h
    · exact hcm _ _ _ rfl

/-- MAIN THEOREM (turn-order form): every state of a whole game run in the rules' turn order
satisfies all invariants, including priority/active seats in range. -/
theorem fcrun_all (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCPrio R.table.n s →
      FCOK (fcrun R ctr cpy dest tgt legal X a is s) ∧ FCPrio R.table.n (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h, hp => ⟨h, hp⟩
  | i :: is, s, h, hp => fcrun_all R ctr cpy dest tgt legal X a is _
      (fcstep_ok R ctr cpy dest tgt legal X a s i h) (fcstep_prio R ctr cpy dest tgt legal X a s i hp)


/-- THEOREM (500.4): when a step or phase ends, every mana pool is empty as the next one begins
(before anything happens in it) -/
theorem pools_empty_on_step (ps : List Mana) : ∀ m ∈ emptyPools ps, m = {} := by
  intro m hm; simp only [emptyPools, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; rfl

theorem emptyPools_length (ps : List Mana) : (emptyPools ps).length = ps.length := by
  simp [emptyPools]

/-- THEOREM (104.3a): a player who concedes has lost the game -/
theorem concede_loses (g : Game) (pl : Nat) (h : pl < g.pls.length) :
    ((concedeG g pl).pls[pl]?).any (fun x => x.lost) = true := by
  simp [concedeG, h]

/-- 104.3a: conceding changes no other player and no object -/
theorem concede_others (g : Game) (pl k : Nat) (hk : k ≠ pl) :
    (concedeG g pl).pls[k]? = g.pls[k]? ∧ (concedeG g pl).objs = g.objs := by
  refine ⟨?_, rfl⟩
  simp only [concedeG, List.getElem?_mapIdx]
  cases g.pls[k]? <;> simp [hk]
/-- THEOREM (514.1): while the active player has more cards in hand than their maximum hand
size, no input ends the cleanup step: the turn position stays where it is -/
theorem cleanup_holds (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = true) :
    (fcstep R ctr cpy dest tgt legal X a s i).pos = s.pos := by
  unfold fcstep; simp only [hd, hh, ite_true]
  unfold discStep; split <;> rfl


/-- THEOREM (603.3b): a player's ordering input sets the rank of each of their own abilities -/
theorem order_sets (g : Game) (pl : Nat) (rk) (k : Nat × Nat) (r : Nat) (h : rk.lookup k = some r)
    (hc : g.objs.any (fun o => o.p.id == k.1 && o.p.ctrl == pl) = true) : (setOrd g pl rk).tord k = r := by
  simp only [setOrd, h, hc, ite_true]

/-- 603.3b: a player cannot order another player's abilities -/
theorem order_not_others (g : Game) (pl : Nat) (rk) (k : Nat × Nat)
    (hc : g.objs.any (fun o => o.p.id == k.1 && o.p.ctrl == pl) = false) : (setOrd g pl rk).tord k = g.tord k := by
  simp only [setOrd]; split <;> simp only [hc, Bool.false_eq_true, ite_false]
/-- 704.5d/e: on a settled board no token is outside the battlefield and no copy of a card
or spell is outside the stack/battlefield (they have ceased to exist) -/
theorem settled_no_ceased (g : Game) (h : Gm.applies g = false) : ∀ o ∈ g.objs, ceases o = false := by
  intro o ho
  simp only [Gm.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.2 o ho


/-- THEOREM (601.2b/c, 601.5): an illegal announcement (no such mode, X without {X}, wrong
number of targets, an illegal target) changes nothing -/
theorem castC_illegal (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : choiceOK R s.cc.c.ps.s.g legal o.p.id o.p.name md x tg = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hf, hc, Bool.false_and]

/-- 601.2b: choosing an alternative or additional cost the card doesn't offer (or one twice)
makes the cast illegal: nothing happens -/
theorem castC_bad_cost (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : costChoiceOK R o.p.name alt adds = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hf, hc, Bool.and_false, Bool.false_and]

/-- 601.2d: an illegal division (a target given 0, parts not adding up) makes the cast illegal -/
theorem castC_bad_div (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : divChoiceOK R o.p.name md tg dv = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hf, hc, Bool.and_false, Bool.false_and]

/-- 118.9: with an alternative cost chosen, it replaces the mana cost -/
theorem costA_alt (R : Rules) (nm j : Nat) (c : Cost) (h : (R.alts nm)[j]? = some c) :
    costA R nm (some j) [] nm = c := by
  simp [costA, List.getD, h]

/-- 601.2f: with no alternative and no additional costs the cost is the mana cost -/
theorem costA_plain (R : Rules) (nm : Nat) : costA R nm none [] = R.cost := by
  funext n; unfold costA; split <;> simp_all

/-- 118.8: each chosen additional cost adds its generic part -/
theorem costA_add_generic (R : Rules) (nm j : Nat) (c : Cost) (h : (R.adds nm)[j]? = some c) :
    (costA R nm none [j] nm).generic = (R.cost nm).generic + c.generic := by
  simp [costA, h, costPlus]

/-- 107.3 + 601.2f: with X = x the spell costs x more generic per {X} -/
theorem costX_generic (R : Rules) (nm x : Nat) :
    (costX R nm x nm).generic = (R.cost nm).generic + x * R.xs nm := by
  simp [costX]

/-- 601.2c: a spell cast with choices resolves with the targets chosen for it -/
theorem tgtC_chosen (s : FC) (tgt) (id : Nat) (c : Nat × Nat × List Tgt) (h : s.chs.lookup id = some c) :
    tgtC s tgt (id, 0) = c.2.2 := by
  simp [tgtC, h]

/-- 601.2b: ... and with the effect of its chosen mode and X -/
theorem effChosen_chosen (R : Rules) (chs kicks) (id : Nat) (c : Nat × Nat × List Tgt) (h : chs.lookup id = some c) :
    effChosen R chs kicks (id, 0) = R.effMX (id, 0) c.1 c.2.1 ((kicks.lookup id).getD []) := by
  simp [effChosen, h]

/-- 601.2d: a spell cast with a division resolves with the effect for that division -/
theorem effChosen_div (R : Rules) (chs kicks dvs) (id : Nat) (c : Nat × Nat × List Tgt) (d : List Nat)
    (h : chs.lookup id = some c) (hd : dvs.lookup id = some d) (hne : d ≠ []) :
    effChosen R chs kicks (id, 0) dvs = R.effDv (id, 0) c.1 c.2.1 ((kicks.lookup id).getD []) d := by
  cases d with
  | nil => exact absurd rfl hne
  | cons a t => simp [effChosen, h, hd]

/-- spells cast without recorded choices, and abilities, resolve exactly as before -/
theorem effChosen_plain (R : Rules) (chs kicks) (k : Nat × Nat) (h : chs.lookup k.1 = none ∨ k.2 ≠ 0) :
    effChosen R chs kicks k = R.eff k := by
  unfold effChosen; rcases h with h | h
  · split <;> simp [h]
  · simp [h]
/-- 707.10: a copy of a spell is marked as a copy, so once it leaves the stack it ceases -/
theorem copy_marked (s : WG) (t : Nat) (c : Option Nat) (o : GO) (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (copyWG s t c).g.objs, x.copy = true ∧ x.p.id = s.g.fresh ∧ x.zone = .stack := by
  unfold copyWG; rw [hf]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, (by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2)⟩

/-! ## 506.3 attack targets: players, planeswalkers, battles -/

/-- THEOREM (506.3, 508.1b): after an attack declaration, every attacking creature attacks a
legal target — an opponent at the table, a planeswalker an opponent controls, or a battle an
opponent protects -/
theorem attack_targets_legal (R ctr cpy dest tgt legal X ap as) (s : CC) (a : Nat)
    (ha : a ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.attackAt ap as) s).atk) :
    atkTgtOK s.c.ps.s.g s.prot R.table.n ap
      ((CMove.apply0 R ctr cpy dest tgt legal X (.attackAt ap as) s).dfd a) = true := by
  simp only [CMove.apply0, attackersOK, List.mem_filter] at ha ⊢
  obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha.1
  cases hf : (as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).find? (·.1 == a) with
  | none =>
    exact absurd (List.find?_eq_none.mp hf x hx) (by simp [hxa])
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    simp only [Option.map_some, Option.getD_some]
    exact (List.mem_filter.mp hy).2

/-- THEOREM (509.1a, 802.4): every block was made by an untapped creature of the player
defending against that attacker: the attacked player, the attacked planeswalker's controller
or the attacked battle's protector (or, if that planeswalker/battle is gone, 506.4c, the
defending player declared for it, 508.5) -/
theorem block_by_defender (R ctr cpy dest tgt legal X dp B) (s : CC) (b : Nat × Nat)
    (hb : b ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk) :
    ∃ d, blkDef s b.2 = some d ∧ b.1 ∈ blockersOf s.c.ps.s.g d := by
  simp only [CMove.apply0, List.mem_filter, Option.any_eq_true] at hb
  obtain ⟨_, d, hd, he⟩ := hb
  simp only [eligibleB, List.contains_iff_mem, List.mem_flatMap, List.mem_map] at he
  obtain ⟨c, hc, _, _, e⟩ := he
  exact ⟨d, hd, e ▸ hc⟩

/-- THEOREM (510.1a): combat damage to a permanent is legal only along a blocking relation
or to the unblocked attacker's own attacked planeswalker/battle -/
theorem obj_damage_where (atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (src t n : Nat)
    (h : combatLegal atk blk dfd (src, .obj t, n) = true) :
    blk.contains (t, src) = true ∨ blk.contains (src, t) = true ∨
      (atk.contains src = true ∧ blk.any (·.2 == src) = false ∧ atkObj (dfd src) = some t) := by
  simp only [combatLegal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ((⟨_, h⟩ | h) | ⟨⟨ha, hb⟩, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨ha, hb, ?_⟩)
    simp only [beq_iff_eq] at h
    rcases h with h | h <;> rw [h] <;> rfl

/-- player damage only ever goes to the player that attacker attacks (an attacker on a
planeswalker or battle never hits a player directly) -/
theorem pl_damage_where (atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (src p n : Nat)
    (h : combatLegal atk blk dfd (src, .pl p, n) = true) : dfd src = .pl p := by
  simp only [combatLegal, Bool.and_eq_true, beq_iff_eq] at h; exact h.2


/-- THEOREM (310.11a): a battle's protector, once chosen, is a seated player other than its
controller, named by that controller (310.9a: who = the controller),
controller, the battle is a Siege on the battlefield, and the choice is made only once -/
theorem protect_ok (R ctr cpy dest tgt legal X who b pl) (s : CC) (hn : s.prot b = none)
    (hs : (CMove.apply0 R ctr cpy dest tgt legal X (.protect who b pl) s).prot b = some pl) :
    (permOf s.c.ps.s.g b).any (fun p => p.siege && p.ctrl == who && p.ctrl != pl) = true ∧ pl < R.table.n := by
  simp only [CMove.apply0] at hs
  split at hs
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2⟩
  · rw [hn] at hs; cases hs

theorem protect_once (R ctr cpy dest tgt legal X who b pl q) (s : CC) (hq : s.prot b = some q) :
    (CMove.apply0 R ctr cpy dest tgt legal X (.protect who b pl) s).prot b = some q := by
  simp only [CMove.apply0]
  split
  · rename_i h; simp [hq] at h
  · exact hq


/-- THEOREM (117.5 + 704.5m/f): after every accepted input, every Aura on the battlefield is
attached to a legal permanent that is on the battlefield, and every creature has toughness > 0 -/
theorem fcAct_board (R ctr cpy dest tgt legal X ap m) (cc : CC) :
    let g := (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g
    (∀ o ∈ (bfView g).bf, o.aura = true → AuraOK (bfView g) o) ∧ (∀ o ∈ (bfView g).bf, o.isCreature = true → 0 < o.tough) :=
  ⟨settled_auras _ (fcAct_settled R ctr cpy dest tgt legal X ap m cc).1,
   settled_tough _ (fcAct_settled R ctr cpy dest tgt legal X ap m cc).1⟩


/-! ## 117.5 across whole games -/

/-- whenever a player can hold priority, no SBA applies and no trigger waits -/
def Settled (s : FC) : Prop :=
  s.cc.c.ps.stepDone = false → Gm.applies s.cc.c.ps.s.g = false ∧ s.cc.c.ps.s.pend = []

theorem fcstep_settled (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : Settled s) :
    Settled (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), Settled { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } :=
    fun R' tg' m _ => fcAct_settled R' ctr cpy dest tg' legal X s.pos.active m s.cc
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
      · exact h
    · show (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPools s.cc.c.pools }).ps.stepDone = false →
        Gm.applies (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPools s.cc.c.pools }).ps.s.g = false ∧
        (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPools s.cc.c.pools }).ps.s.pend = []
      generalize ({ s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPools s.cc.c.pools } : CS) = c
      intro hd
      by_cases hc : c.ps.stepDone = true
      · simp [settleC, hc] at hd
      · exact settleC_settled R c (by simpa using hc)
  · split
    · split
      · exact h
      · exact fun _ => fcAct_settled _ ctr cpy dest _ legal X s.pos.active _ _
    · split; exact hcm _ _ _; exact h
    · split; exact hcm _ _ _; exact h
    · split; exact hcm _ _ _; exact h
    · rename_i j
      split
      · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
      · exact h
    · split; exact hcm _ _ _; exact h
    · exact h
    · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
    · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
    · split
      · exact h
      · split
        · exact hcm _ _ _
        · exact h
    · exact hcm _ _ _

/-- THEOREM (117.5, whole games): in every state of a game run in turn order, whenever a
player can hold priority, no state-based action applies and no triggered ability waits —
so (704.5) no creature with lethal damage or toughness ≤ 0, no illegal Aura, no player at
0 life is ever left standing while someone acts -/
theorem fcrun_settled (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    Settled s → Settled (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => fcrun_settled R ctr cpy dest tgt legal X a is _ (fcstep_settled R ctr cpy dest tgt legal X a s i h)


/-- THEOREM (504.1, 614.11): in the turn flow the draw step's draw is replaced when a draw
replacement applies — the replacement's effect happens instead of the draw -/
theorem draw_step_replaced (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (e : EffI)
    (hp : p.step = .draw) (he : X.drawR s.g p.active = some e) :
    entW0 R X p s = window (wsys R.abil) R.table.n p.active { s with g := e.run s.g } := by
  simp [entW0, hp, drawC, he]


/-- THEOREM (305.2): once the player has used every land drop they have this turn, another
land input changes nothing (with no extra drops: a second land is refused) -/
theorem extra_land_refused (R ctr cpy dest tgt legal X a) (s : FC) (i : Nat)
    (hd : landsAllowed R s.cc.c.ps.s.g s.pos.active ≤ s.drops) (hs : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  have : mayLandF R s i = false := by simp [mayLandF]; intros; omega
  simp [fcstep, hs, this]

theorem second_land_refused (R ctr cpy dest tgt legal X a) (s : FC) (i : Nat)
    (hx : ∀ n, R.extraLands n = 0) (hp : R.extraP s.pos.active = 0) (hd : s.drops ≠ 0) (hs : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  apply extra_land_refused R ctr cpy dest tgt legal X a s i _ hs
  have h0 : ∀ l : List GO, (l.map fun o => R.extraLands o.p.name).sum = 0 := by
    intro l; induction l <;> simp_all
  simp only [landsAllowed, h0, hp]; omega

/-- THEOREM (305.1, 116.2a): a land is only played in a main phase, with priority held by the
active player and an empty stack -/
theorem land_when (R : Rules) (s : FC) (i : Nat) (h : mayLandF R s i = true) :
    (s.pos.step = .main1 ∨ s.pos.step = .main2) ∧ s.cc.c.ps.holder = s.pos.active ∧
    s.cc.c.ps.s.stack = [] := by
  simp only [mayLandF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩


/-! ## 104.2a / 104.3: the game ends when at most one player is left in it -/

def inGame (g : Game) (p : Nat) : Bool := (g.pls[p]?).any (fun x => !x.lost)

def alive (n : Nat) (g : Game) : List Nat := (List.range n).filter (inGame g)

/-- 104.2a: a multiplayer game is over once no more than one player remains -/
def gameOver (n : Nat) (s : FC) : Bool := decide (2 ≤ n) && decide ((alive n s.cc.c.ps.s.g).length ≤ 1)

/-- 800.4a: the player holding priority or the active player has left the game -/
def out (s : FC) : Bool := !inGame s.cc.c.ps.s.g s.cc.c.ps.holder || !inGame s.cc.c.ps.s.g s.pos.active

/-- the whole flow, stopping when the game is over -/
def gstep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn) : FC :=
  if gameOver R.table.n s then s
  -- 800.4a: a player who has left the game makes no choices: on their turn or with their
  -- priority, the only thing that happens is a pass
  else if out s then fcstep R ctr cpy dest tgt legal X a s (.m .pass)
  else fcstep R ctr cpy dest tgt legal X a s i

def grun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (gstep R ctr cpy dest tgt legal X a) s

/-- THEOREM (104.2a): once the game is over nothing changes any more, whatever is input -/
theorem over_final (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    gameOver R.table.n s = true → grun R ctr cpy dest tgt legal X a is s = s
  | [], _, _ => rfl
  | i :: is, s, h => by
    have e : gstep R ctr cpy dest tgt legal X a s i = s := by simp [gstep, h]
    simp only [grun, List.foldl_cons, e]
    exact over_final R ctr cpy dest tgt legal X a is s h

/-- 104.2a: in a finished game with a player left, that player is the only one still in it (the winner) -/
theorem one_winner (n : Nat) (s : FC) (h : gameOver n s = true) (p q : Nat)
    (hp : p ∈ alive n s.cc.c.ps.s.g) (hq : q ∈ alive n s.cc.c.ps.s.g) : p = q := by
  simp only [gameOver, Bool.and_eq_true, decide_eq_true_eq] at h
  match hl : alive n s.cc.c.ps.s.g, hp, hq with
  | [x], hp, hq => simp at hp hq; rw [hp, hq]
  | [], hp, _ => cases hp
  | _ :: _ :: _, _, _ => rw [hl] at h; simp at h

/-- every whole-game theorem carries over to the stopping flow -/
theorem grun_all (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCPrio R.table.n s → Settled s →
      FCOK (grun R ctr cpy dest tgt legal X a is s) ∧ FCPrio R.table.n (grun R ctr cpy dest tgt legal X a is s) ∧
      Settled (grun R ctr cpy dest tgt legal X a is s)
  | [], _, h, hp, hs => ⟨h, hp, hs⟩
  | i :: is, s, h, hp, hs => by
    simp only [grun, List.foldl_cons]
    apply grun_all R ctr cpy dest tgt legal X a is
    all_goals (unfold gstep; split)
    all_goals (try split)
    all_goals first
      | assumption
      | exact fcstep_ok R ctr cpy dest tgt legal X a s _ h
      | exact fcstep_prio R ctr cpy dest tgt legal X a s _ hp
      | exact fcstep_settled R ctr cpy dest tgt legal X a s _ hs


/-- THEOREM (800.4a): a player who has left the game has no say: while they hold priority or
it is their turn, every input has exactly the same effect (a pass) -/
theorem out_no_say (R ctr cpy dest tgt legal X a) (s : FC) (i j : FIn) (h : out s = true) :
    gstep R ctr cpy dest tgt legal X a s i = gstep R ctr cpy dest tgt legal X a s j := by
  simp [gstep, h]

end CR.GameValidAll

import CR.GameValidStack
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
    (hpr : PrioOK R.table.n s.c) :
    Valid R.table.n (cplay R ctr cpy dest tgt legal X ms s) :=
  ⟨no_invalid_game_state R ctr cpy dest tgt legal X ms s hms hid hf hst hp ht hz,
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
    (tgt : (Nat × Nat) → List Nat) (legal : Game → Nat → Bool) (a : Bool)
    (st : FS × List Mana) (m : Move) : FS × List Mana :=
  if st.1.ps.stepDone then (advStep R.table.n a st.1, st.2)
  else
    let c := (TMove.base m).applyT R ctr cpy dest tgt legal ⟨st.1.ps, st.2⟩
    ({ st.1 with ps := c.ps }, c.pools)

def frun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Nat) (legal : Game → Nat → Bool) (a : Bool)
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

inductive FIn where
  | m (mv : Move)
  | attack (as : List (Nat × Nat))   -- (attacker, player it attacks)
  | block (B : List (Nat × Nat))
  | fight (asg : List (Nat × Tgt × Nat))

def fsOf (s : FC) : FS := ⟨s.pos, s.cc.c.ps, s.again⟩

def fcstep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Nat) (legal : Game → Nat → Bool) (X : RCtx) (a : Bool)
    (s : FC) (i : FIn) : FC :=
  let ap := s.pos.active
  let dp := (ap + 1) % R.table.n
  let cm := fun (m : CMove) => { s with cc := m.apply R ctr cpy dest tgt legal X s.cc }
  if s.cc.c.ps.stepDone then
    let f := advStep R.table.n a (fsOf s)
    -- 506.1: a new combat starts with no attackers, blocks or damage steps
    let cc0 := if f.pos.step = .beginCombat then { c := s.cc.c } else s.cc
    { pos := f.pos, again := f.again, cc := prune { cc0 with c := { s.cc.c with ps := f.ps } } }
  else match i with
    | .m mv => cm (.t (.base mv))
    | .attack as => if s.pos.step = .attackers then cm (.attackAt ap as) else s      -- 508.1
    | .block B => if s.pos.step = .blockers then cm (.block dp B) else s              -- 509.1
    | .fight asg => if s.pos.step = .damage then cm (.fight dp asg) else s            -- 510

def fcrun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Nat) (legal : Game → Nat → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (fcstep R ctr cpy dest tgt legal X a) s

def FCOK (s : FC) : Prop := Inv s.cc.c ∧ Valid₆ s.cc.c.ps.s ∧ CombatOK s.cc

theorem fcstep_ok (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCOK s) :
    FCOK (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hcm : ∀ m : CMove, FCOK { s with cc := m.apply R ctr cpy dest tgt legal X s.cc } := fun m =>
    ⟨(cmove_ok R ctr cpy dest tgt legal X m s.cc h.1 h.2.1).1,
     (cmove_ok R ctr cpy dest tgt legal X m s.cc h.1 h.2.1).2, cmove_combat R ctr cpy dest tgt legal X m s.cc⟩
  unfold fcstep; dsimp only
  split
  · have e := enter_ok
      (if s.pos.step = .cleanup && s.again then s.pos else advance R.table.n a s.pos) s.cc.c h.1 h.2.1
    refine ⟨?_, ?_, prune_ok _⟩
    · show Inv { s.cc.c with ps := (advStep R.table.n a (fsOf s)).ps }
      unfold advStep; dsimp only; exact e.1
    · show Valid₆ ({ s.cc.c with ps := (advStep R.table.n a (fsOf s)).ps } : CS).ps.s
      unfold advStep; dsimp only; exact e.2
  · split
    · exact hcm _
    · split; exact hcm _; exact h
    · split; exact hcm _; exact h
    · split; exact hcm _; exact h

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

def FCPrio (n : Nat) (s : FC) : Prop := PrioOK n s.cc.c ∧ s.pos.active < n

theorem fcstep_prio (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCPrio R.table.n s) :
    FCPrio R.table.n (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hn := R.table.hn
  have hcm : ∀ m : CMove, FCPrio R.table.n { s with cc := m.apply R ctr cpy dest tgt legal X s.cc } :=
    fun m => ⟨cmove_prio R ctr cpy dest tgt legal X m s.cc h.1, h.2⟩
  unfold fcstep; dsimp only
  split
  · have hp : (if s.pos.step = .cleanup && s.again then s.pos else advance R.table.n a s.pos).active < R.table.n := by
      split
      · exact h.2
      · exact advance_active_lt _ hn _ _ h.2
    unfold advStep; dsimp only
    exact ⟨⟨hp, hp, hn⟩, hp⟩
  · split
    · exact hcm _
    · split; exact hcm _; exact h
    · split; exact hcm _; exact h
    · split; exact hcm _; exact h

/-- MAIN THEOREM (turn-order form): every state of a whole game run in the rules' turn order
satisfies all invariants, including priority/active seats in range. -/
theorem fcrun_all (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCPrio R.table.n s →
      FCOK (fcrun R ctr cpy dest tgt legal X a is s) ∧ FCPrio R.table.n (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h, hp => ⟨h, hp⟩
  | i :: is, s, h, hp => fcrun_all R ctr cpy dest tgt legal X a is _
      (fcstep_ok R ctr cpy dest tgt legal X a s i h) (fcstep_prio R ctr cpy dest tgt legal X a s i hp)

/-- 704.5d/e: on a settled board no token is outside the battlefield and no copy of a card
or spell is outside the stack/battlefield (they have ceased to exist) -/
theorem settled_no_ceased (g : Game) (h : Gm.applies g = false) : ∀ o ∈ g.objs, ceases o = false := by
  intro o ho
  simp only [Gm.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.2 o ho

/-- 707.10: a copy of a spell is marked as a copy, so once it leaves the stack it ceases -/
theorem copy_marked (s : WG) (t : Nat) (o : GO) (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (copyWG s t).g.objs, x.copy = true ∧ x.p.id = s.g.fresh ∧ x.zone = .stack := by
  unfold copyWG; rw [hf]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, (by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2)⟩

end CR.GameValidAll

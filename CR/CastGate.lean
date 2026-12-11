import CR.GameMain
/-!
# 101.2 for casting in the whole-game loop: "can't cast" beats "may cast as though it had flash"

GAPS 253. In the whole-game loop casting timing came only from the card (`Rules.sorc`, 307.1/
304.5), and nothing could forbid a cast. Two kinds of effects were missing:

* permissions (702.8a flash-granting, 601.3 "you may cast ... as though it had flash"): a state-
  dependent `flash s pl name`; the step uses `rulesAt`: the card's timing restriction drops when
  the priority holder has that permission;
* prohibitions (101.2 "can't cast", "can't activate"): a state-dependent `cantCast s pl name`,
  `cantAct s pl src`; such an input changes nothing.

THEOREMS
* `crun_ok`           : every whole-game invariant (`GameMain.GameOK`) holds under both;
* `cant_beats_flash`  : a prohibited cast changes nothing, whatever permissions exist (101.2);
* `cant_act_nothing`  : same for a prohibited activation;
* `flash_only_adds`   : a permission never forbids a cast the card's own timing allowed;
* `flash_any_time`    : with the permission, the timing check passes at any priority;
* `sorcery_timing`    : GAPS 254, sorcery timing now uses the real phase (307.1);
* `cost_in_force`     : 601.2f cost increases/reductions in force apply at cast (GAPS 255);
* `lost_cant_activate`/`lost_no_mana`/`granted_in_force`: layer-6 ability grants and losses
                        for activated and mana abilities (GAPS 256);
* `none_same`         : with no permissions or prohibitions the step is the plain `lstep`
                        in the real phase.
-/
namespace CR.CastGate
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

structure CPerm where
  flash    : FC → Nat → Nat → Bool := fun _ _ _ => false   -- (state, player, card name)
  cantCast : FC → Nat → Nat → Bool := fun _ _ _ => false   -- (state, player, card name)
  cantAct  : FC → Nat → Nat → Bool := fun _ _ _ => false   -- (state, player, source id)
  incr     : FC → Nat → Nat → Nat := fun _ _ _ => 0       -- 601.2f cost increases in force
  red      : FC → Nat → Nat → Nat := fun _ _ _ => 0       -- 601.2f cost reductions in force
  abG      : FC → GO → List Ab → List Ab := fun _ _ l => l    -- 613.1f layer 6: activated abilities
  mabG     : FC → GO → List MAb → List MAb := fun _ _ l => l  -- 613.1f layer 6: mana abilities
  extraL   : FC → Nat → Nat := fun _ _ => 0                  -- 305.2: extra land drops granted this turn
  trigG    : FC → GO → List GPat → List GPat := fun _ _ l => l -- 613.1f layer 6: triggered abilities

def isMainStep (s : FC) : Bool := s.pos.step == .main1 || s.pos.step == .main2

/-- the rules in force in state s: the priority holder's flash permissions lift sorcery timing;
`main` is the REAL phase (GAPS 254: `Rules.main` was one fixed Bool for the whole game, so
sorcery-speed spells were castable in every step or in none) -/
def rulesAt (R : Rules) (P : CPerm) (s : FC) : Rules :=
  { R with sorc := fun n => R.sorc n && !P.flash s s.cc.c.ps.holder n, main := isMainStep s,
           extraP := fun pl => R.extraP pl + P.extraL s pl,
           abil := fun o => P.trigG s o (R.abil o),
           abG := fun o l => P.abG s o (R.abG o l), mabG := fun o l => P.mabG s o (R.mabG o l),
           cost := fun n => totalCost (R.cost n) (P.incr s s.cc.c.ps.holder n) (P.red s s.cc.c.ps.holder n) }

def castName (s : FC) (pl i : Nat) : Option Nat := (findHand s.cc.c.ps.s.g pl i).map (·.p.name)

def cgate (P : CPerm) (s : FC) : FIn → Bool
  | .m (.cast pl i) _ => !((castName s pl i).any (P.cantCast s pl))
  | .m (.act pl src _ _) _ => !P.cantAct s pl src
  | _ => true

section run
variable (R : Rules) (P : CPerm) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

def cstep (s : FC) (i : FIn) : FC :=
  if cgate P s i then lstep (rulesAt R P s) ctr cpy dest tgt legal X a s i else s

def crun (is : List FIn) (s : FC) : FC := is.foldl (cstep R P ctr cpy dest tgt legal X a) s
end run

theorem rulesAt_ok (R : Rules) (P : CPerm) (s : FC) (hR : RulesOK R.table.n R) :
    RulesOK (rulesAt R P s).table.n (rulesAt R P s) := hR

/-- THEOREM: under permissions and prohibitions, every input sequence keeps every invariant -/
theorem crun_ok (R : Rules) (hR : RulesOK R.table.n R) (P : CPerm) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) : ∀ (is : List FIn) (s : FC), GameOK R.table.n s →
    GameOK R.table.n (crun R P ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => by
    simp only [crun, List.foldl_cons]
    apply crun_ok R hR P X hX ctr cpy dest tgt legal a is
    unfold cstep; split
    · exact lrun_ok (rulesAt R P s) (rulesAt_ok R P s hR) X hX ctr cpy dest tgt legal a [i] s h
    · exact h

/-- THEOREM: from a fresh game, any input sequence, permissions and prohibitions -/
theorem cast_game_ok (R : Rules) (hR : RulesOK R.table.n R) (P : CPerm) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (is : List FIn) : GameOK R.table.n (crun R P ctr cpy dest tgt legal X a is s) :=
  crun_ok R hR P X hX ctr cpy dest tgt legal a is s (fresh_ok _ s hs)

/-- THEOREM (101.2): a cast the player can't make changes nothing, whatever permissions exist -/
theorem cant_beats_flash (R : Rules) (P : CPerm) (ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat)
    (o : GO) (ho : findHand s.cc.c.ps.s.g pl i = some o) (hc : P.cantCast s pl o.p.name = true) :
    cstep R P ctr cpy dest tgt legal X a s (.m (.cast pl i)) = s := by
  have : cgate P s (.m (.cast pl i)) = false := by simp [cgate, castName, ho, hc]
  simp [cstep, this]

theorem cant_act_nothing (R : Rules) (P : CPerm) (ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat)
    (hc : P.cantAct s pl src = true) :
    cstep R P ctr cpy dest tgt legal X a s (.m (.act pl src k cs)) = s := by
  have : cgate P s (.m (.act pl src k cs)) = false := by simp [cgate, hc]
  simp [cstep, this]

/-- THEOREM: a permission only adds: a cast the card's own timing allows stays allowed -/
theorem flash_only_adds (R : Rules) (P : CPerm) (s : FC) (n : Nat) (m own empty : Bool)
    (h : mayCast (R.sorc n) m own empty = true) :
    mayCast ((rulesAt R P s).sorc n) m own empty = true := by
  simp only [rulesAt, mayCast] at *
  cases hs : R.sorc n <;> simp_all

/-- THEOREM (702.8a/601.3): with the permission, timing never blocks the cast -/
theorem flash_any_time (R : Rules) (P : CPerm) (s : FC) (n : Nat) (m own empty : Bool)
    (h : P.flash s s.cc.c.ps.holder n = true) :
    mayCast ((rulesAt R P s).sorc n) m own empty = true := by
  simp [rulesAt, mayCast, h]

/-- THEOREM (307.1/117.1a): without a permission, a sorcery-speed card passes the timing check
only in a main phase of its caster's own turn with an empty stack -/
theorem sorcery_timing (R : Rules) (P : CPerm) (s : FC) (n : Nat) (own empty : Bool)
    (hs : R.sorc n = true) (hf : P.flash s s.cc.c.ps.holder n = false)
    (h : mayCast ((rulesAt R P s).sorc n) (rulesAt R P s).main own empty = true) :
    (s.pos.step = .main1 ∨ s.pos.step = .main2) ∧ own = true ∧ empty = true := by
  simp only [rulesAt, mayCast, hs, hf, isMainStep] at h
  simp at h; obtain ⟨⟨hm, ho⟩, he⟩ := h
  exact ⟨by rcases hm with hm | hm <;> simp_all, ho, he⟩

/-- THEOREM (601.2f): the cost a spell is cast for in state s is the card's cost plus the
increases, then minus the reductions; colored symbols are never reduced -/
theorem cost_in_force (R : Rules) (P : CPerm) (s : FC) (n : Nat) :
    ((rulesAt R P s).cost n).colored = (R.cost n).colored ∧
    ((rulesAt R P s).cost n).generic =
      (R.cost n).generic + P.incr s s.cc.c.ps.holder n - P.red s s.cc.c.ps.holder n := by
  simp [rulesAt, totalCost]

/-- increases before reductions (601.2f): a {1} increase and a {2} reduction on a one-generic
spell leave 0, where reducing first (floored at 0) would leave 1 -/
theorem incr_first : (1 + 1 - 2 : Nat) = 0 ∧ ((1 - 2 : Nat) + 1) = 1 := by decide

/-- THEOREM (613.1f layer 6, "loses all abilities"): an object whose abilities are all removed
in state s can't activate anything: the input changes nothing -/
theorem lost_cant_activate (R : Rules) (P : CPerm) (s : FC) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO)
    (hf : findBf c.ps.s.g src = some o) (hl : ∀ l, P.abG s o l = []) :
    Move.apply (rulesAt R P s) (.act pl src k cs) c = c := by
  simp only [Move.apply, rulesAt, activate, actBf]
  split
  · rfl
  · rw [hf]; simp only; split
    · rfl
    · simp [hl]

theorem lost_no_mana (R : Rules) (P : CPerm) (s : FC) (c : CS) (pl src k : Nat) (paying : Bool) (o : GO)
    (hf : findBf c.ps.s.g src = some o) (hl : ∀ l, P.mabG s o l = []) :
    Move.apply (rulesAt R P s) (.mana pl src k paying) c = c := by
  simp only [Move.apply, rulesAt, activateMana]
  split
  · rfl
  · rw [hf]; simp only; split
    · rfl
    · simp [hl]

/-- THEOREM (layer 6 grant): a granted activated ability is activated like a printed one:
the object's ability list in force is the printed list after every grant/loss in force -/
theorem granted_in_force (R : Rules) (P : CPerm) (s : FC) (o : GO) :
    (rulesAt R P s).abG o ((rulesAt R P s).ab o.p.name) = P.abG s o (R.abG o (R.ab o.p.name)) := rfl

/-- THEOREM (layer 6, triggers): in state s an object's triggered abilities are its printed ones
after every grant/loss in force; an object that lost them all triggers nothing but ward, cascade and the W3 keyword table (GAPS 257; all read live kwP6, which loses-all empties) -/
theorem trig_in_force (R : Rules) (P : CPerm) (s : FC) (o : GO) :
    (rulesAt R P s).abil o = P.trigG s o (R.abil o) := rfl

theorem lost_no_trigger (R : Rules) (P : CPerm) (s : FC) (pre post : Game) (e : Event)
    (hl : ∀ o l, P.trigG s o l = []) : fires (rulesAt R P s).abil pre post e = wardFires (lookIn pre post e) e ++ (cascFires (lookIn pre post e) e ++ tabFires (lookIn pre post e) e) := by
  simp [fires, rulesAt, hl]

/-- THEOREM (305.2): land drops allowed in state s include the extra drops granted by resolved effects -/
theorem extra_lands (R : Rules) (P : CPerm) (s : FC) (g : Game) (pl : Nat) :
    landsAllowed (rulesAt R P s) g pl = landsAllowed R g pl + P.extraL s pl := by
  simp only [landsAllowed, rulesAt]; omega

/-- THEOREM: no permissions and no prohibitions = the plain whole-game step, in the real phase -/
theorem none_same (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn) :
    cstep R {} ctr cpy dest tgt legal X a s i =
      lstep { R with main := isMainStep s } ctr cpy dest tgt legal X a s i := by
  have hR : rulesAt R {} s = { R with main := isMainStep s } := by
    cases R; simp only [rulesAt, Bool.not_false, Bool.and_true, totalCost, Nat.add_zero, Nat.sub_zero]
  have hg : cgate {} s i = true := by
    cases i with
    | m mv _ => cases mv <;> simp [cgate]
    | _ => rfl
  simp only [cstep, hg, ite_true, hR]

end CR.CastGate

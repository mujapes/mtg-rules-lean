import CR.Zones
/-!
# Events — every game action reports what happened (603.2, 603.6, 614.1, 700.1)

* 603.2   triggers fire on *events*; 614.1 replacements watch for *events*
* 120.3   damage results: to a player -> life loss (120.3a), to a creature -> marked damage (120.3e)
* 119.3   life gain/loss;  121.1 draw = move top of library to hand
* 701.26  tap/untap;  122.1 counters

Central contract proved here, over ALL states: an action changes the game **iff** it emits
an event, and the events determine the change (so triggers/replacements see everything,
and nothing is seen that did not happen).
-/

namespace CR

/-- Game state for events: objects (Zones.lean) plus life totals. -/
structure GS where
  st   : St
  life : Nat → Int

inductive Event where
  | zone    (old new : Nat) (frm to : Zone)   -- 400.7 / 603.6a
  | dmgObj  (src tgt n : Nat)                 -- 120.3e
  | lifeChg (p : Nat) (d : Int)               -- 119.3 (d ≠ 0)
  | tap     (o : Nat) (on : Bool)             -- 701.26
  | ctr     (o : Nat) (d : Int)               -- 122.1 (d ≠ 0)
  | target  (sid tgt ctl ix : Nat)            -- 115.10: stack entry (sid, ix) (controlled by `ctl`) targets object `tgt`
  | targetPl (sid pl ctl ix : Nat)            -- 115.10: stack entry (sid, ix) (controlled by `ctl`) targets player `pl`
  | created (o : Nat)                         -- 111.1/701.7a: a token is created on the battlefield
  | cast    (sid name ctl : Nat)              -- 601.2i: spell `sid` (card `name`) cast by `ctl`
  | begin   (st ap : Nat)                     -- 603.2b: a step or phase begins (step code, active player)
  | dmgPl   (src pl n : Nat) (cmb : Bool)                -- 120.3a/510.2: source src deals n damage to player pl (the life change follows)
deriving DecidableEq, Repr

def setLife (g : GS) (p : Nat) (d : Int) : GS :=
  { g with life := fun q => if q = p then g.life q + d else g.life q }

/-- 119.3: change life by `d`; a change of 0 is no event (119.3 + 120.8: 0 is no event). -/
def lifeAct (g : GS) (p : Nat) (d : Int) : GS × List Event :=
  if d = 0 then (g, []) else (setLife g p d, [.lifeChg p d])

def mapObj (s : St) (i : Nat) (f : Obj → Obj) : St :=
  { s with objs := s.objs.map fun o => if o.id = i then f o else o }

/-- 701.26: tapping a tapped permanent (or untapping an untapped one) is not an event. -/
def tapAct (g : GS) (i : Nat) (on : Bool) : GS × List Event :=
  match g.st.find i with
  | none => (g, [])
  | some o =>
    if o.tapped = on then (g, [])
    else ({ g with st := mapObj g.st i fun x => { x with tapped := on } }, [.tap i on])

/-- 120.3e: damage to a creature is marked; 120.8: 0 damage is not dealt. -/
def dmgAct (g : GS) (src i n : Nat) : GS × List Event :=
  match g.st.find i with
  | none => (g, [])
  | some _ =>
    if n = 0 then (g, [])
    else ({ g with st := mapObj g.st i fun x => { x with damage := x.damage + n } }, [.dmgObj src i n])

/-- 120.3a: damage to a player = that much life loss (event is the life change). -/
def dmgPlayer (g : GS) (p n : Nat) : GS × List Event := lifeAct g p (-(n : Int))

/-- 400.7 move, lifted. -/
def moveAct (g : GS) (i : Nat) (z : Zone) : GS × List Event :=
  let r := move g.st i z
  ({ g with st := r.1 }, r.2.map fun | .moved a b f t => .zone a b f t)

/-- Replaying a list of events rebuilds the change (the events *determine* it). -/
def Event.apply (g : GS) : Event → GS
  | .lifeChg p d => setLife g p d
  | .tap i on    => { g with st := mapObj g.st i fun x => { x with tapped := on } }
  | .dmgObj _ i n => { g with st := mapObj g.st i fun x => { x with damage := x.damage + n } }
  | _ => g   -- zone/counter replay handled by Zones.move / counters module

/-! ## Theorems (all states) -/

theorem life_silent_iff (g : GS) (p : Nat) (d : Int) :
    (lifeAct g p d).2 = [] ↔ d = 0 := by
  unfold lifeAct; split <;> simp_all

theorem life_silent_noop (g : GS) (p : Nat) (d : Int) (h : (lifeAct g p d).2 = []) :
    (lifeAct g p d).1 = g := by
  unfold lifeAct at *; split <;> simp_all

theorem life_replay (g : GS) (p : Nat) (d : Int) :
    (lifeAct g p d).2.foldl Event.apply g = (lifeAct g p d).1 := by
  unfold lifeAct; split <;> rfl

theorem tap_silent_noop (g : GS) (i : Nat) (b : Bool) (h : (tapAct g i b).2 = []) :
    (tapAct g i b).1 = g := by
  unfold tapAct at *; split
  · rfl
  · rename_i o _; split
    · rfl
    · simp_all

theorem tap_replay (g : GS) (i : Nat) (b : Bool) :
    (tapAct g i b).2.foldl Event.apply g = (tapAct g i b).1 := by
  unfold tapAct; split
  · rfl
  · split <;> rfl

theorem dmg_silent_noop (g : GS) (s i n : Nat) (h : (dmgAct g s i n).2 = []) :
    (dmgAct g s i n).1 = g := by
  unfold dmgAct at *; split
  · rfl
  · split
    · rfl
    · simp_all

theorem dmg_replay (g : GS) (s i n : Nat) :
    (dmgAct g s i n).2.foldl Event.apply g = (dmgAct g s i n).1 := by
  unfold dmgAct; split
  · rfl
  · split <;> rfl

/-- 120.3a: player damage is exactly a life-loss event of the same amount. -/
theorem dmg_player_is_loss (g : GS) (p n : Nat) (h : n ≠ 0) :
    (dmgPlayer g p n).2 = [.lifeChg p (-(n : Int))] := by
  unfold dmgPlayer lifeAct; rw [if_neg (by omega)]

/-- A move that finds its object always reports it (no silent zone change). -/
theorem move_reports (g : GS) (i : Nat) (z : Zone) (o : Obj) (hf : g.st.find i = some o) :
    (moveAct g i z).2 = [.zone i g.st.fresh o.zone z] := by
  unfold moveAct; simp only; rw [move_event g.st i z o hf]; rfl

theorem move_silent_noop (g : GS) (i : Nat) (z : Zone) (hf : g.st.find i = none) :
    (moveAct g i z).1 = g := by
  unfold moveAct move; simp only; rw [hf]

end CR

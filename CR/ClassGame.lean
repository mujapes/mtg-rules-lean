import CR.ClassLevel
import CR.ObjectWords
import CR.GameValidP2
/-!
# 717 Class level ON THE GAME (R17, GAPS 306: ClassLevel connected)

717.2b: "A level is a designation that any permanent can have. A Class retains its level even if it
stops being a Class. Levels are not a copiable characteristic." So the level lives in the
permanent's designation list `Perm.des` as `SB.Desig.classLevel n` (R17 hub edit), which gives for
free: not copiable (chars does not read des), cleared on a zone change (Perm.reborn,
400.7), and set by the loop's existing effect `EffI.desig`.

* `levelOf p`: the level; 717.2d none = 1
* `gainE t N`: the resolving level-N bar ("this Class's level becomes N", 717.2a) as a loop effect:
  read the level, drop that designation, add level N (EffI.look + EffI.desig)
* activation legality is ClassLevel.act on `levelOf` (level N-1, sorcery timing)
* 717.4/711.7: class levels and level counters (LevelCtr) are different things: the level reads
  only `des`, level counters live in `ctrs`
-/
namespace CR.ClassGame
open CR CR.Gm CR.GameValid

/-- the class levels a permanent is designated with (at most one when only gainE sets them) -/
def lvls (p : SB.Perm) : List Nat := p.des.filterMap fun d => match d with | .classLevel n => some n | _ => none

/-- 717.2d: a permanent with no level is treated as level 1 -/
def levelOf (p : SB.Perm) : Nat := (lvls p).head?.getD 1

/-- the level of object t in the game (1 if it is gone or has none) -/
def levelG (g : Game) (t : Nat) : Nat := ((g.objs.find? fun o => o.p.id == t && onBf o).map (levelOf ·.p)).getD 1

/-- 717.2a: "this Class's level becomes N" as a loop effect on the real Game -/
def gainE (t N : Nat) : EffI :=
  .look (fun g => levelG g t) fun l => .seq (.desig t (.classLevel l) false) (.desig t (.classLevel N) true)

/-- 717.2a: the level bar can be activated only at level N-1 with sorcery timing (ClassLevel.act on the game's level) -/
def canGain (sorc : Bool) (p : SB.Perm) (N : Nat) : Bool := (ClassLevel.act sorc (levelOf p) N).isSome

theorem levelOf_none (p : SB.Perm) (h : lvls p = []) : levelOf p = 1 := by simp [levelOf, h]

/-- the designation step itself: replacing level l by level N leaves level N -/
theorem desF_level (p : SB.Perm) (l N : Nat) (h : ∀ n, SB.Desig.classLevel n ∈ p.des → n = l) :
    levelOf (desF (.classLevel N) true (desF (.classLevel l) false p)) = N :=
by
  have h0 : ∀ d ∈ p.des.filter (· != SB.Desig.classLevel l),
      (match d with | .classLevel n => some n | _ => none) = (none : Option Nat) := by
    intro d hd
    rw [List.mem_filter] at hd
    cases d <;> first | rfl | (rename_i n; have := h n hd.1; subst this; simp at hd)
  have hn : (p.des.filter (· != SB.Desig.classLevel l)).filterMap
      (fun d => match d with | .classLevel n => some n | _ => none) = [] := List.filterMap_eq_nil_iff.mpr h0
  unfold levelOf lvls desF
  simp only [Bool.false_eq_true, ite_false, ite_true]
  split
  · rename_i hc
    exfalso
    simp at hc; exact hc.2 (h N hc.1)
  · simp [List.filterMap_cons, hn]

/-- 717.2b: the level is not a copiable characteristic -/
theorem level_not_copiable (p : SB.Perm) (d : SB.Desig) (on : Bool) :
    Gm.chars (desF d on p) = Gm.chars p :=
by
  unfold desF Gm.chars; split <;> (try split) <;> rfl

/-- 400.7: a permanent that changes zones is a new object with no level (level 1 again) -/
theorem reborn_level (p : SB.Perm) : levelOf p.reborn = 1 := by
  simp [levelOf, lvls, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

/-- 717.2a: gaining a level is only possible from level N-1 (no skipping), with sorcery timing -/
theorem canGain_iff (sorc : Bool) (p : SB.Perm) (N : Nat) :
    canGain sorc p N = true ↔ sorc = true ∧ levelOf p + 1 = N := by
  unfold canGain ClassLevel.act; split <;> simp_all


/-- 717.4/711.7: level counters (702.87, Perm.ctrs kind CK.level) do not change a Class level -/
theorem level_ignores_counters (k n : Nat) (p : SB.Perm) : levelOf (addC k n p) = levelOf p := rfl

end CR.ClassGame

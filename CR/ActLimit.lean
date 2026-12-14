import CR.GameValidAllP4
/-!
# 602.5b/602.5c: "activate only once each turn" belongs to the object and to that ability (R22)

The loop refuses an activation past the ability's per-turn limit (GameValidAll.actBlocked, read in
fcstep's `.m` branch). The count is kept per (object id, ability index) in FC.acts.

* 602.5b  the restriction stays with the object when its controller changes: who activates does
          not matter (blocked_any_player), and two states whose source object has the same name
          and abilities block alike, whatever else changed about it (blocked_same_obj)
* 602.5c  activations of another ability, or of the same ability of another object, do not count
          (other_ability_free, other_object_free)
* a limit of n blocks exactly when n activations were recorded (blocked_iff); with no limit it never
  blocks (unlimited_free)
* 606.3 (R26, GAPS 322) loyalty abilities: once per turn per permanent (loy_once, loy_first; the
          loop record FC.acts is reset in the untap step) and at sorcery speed (loy_sorcery)
* 606.4-606.6 the loyalty cost is paid as the activation happens (Gm.loyG, loyG_src); a cost removing
          more counters than the permanent has stops the activation (loy_short)
* 701.71a/122.1 Prim.loy puts loyalty counters (prim_loy)
-/
namespace CR.ActLimit
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 602.5b: the limit does not depend on the player activating -/
theorem blocked_any_player (R : Rules) (s : FC) (pl pl' src k : Nat) (cs : List Nat) :
    actBlocked R s (.act pl src k cs) = actBlocked R s (.act pl' src k cs) := rfl

theorem blocked_iff (R : Rules) (s : FC) (pl src k : Nat) (cs : List Nat) (o : GO) (ab) (n : Nat)
    (ho : findBf s.cc.c.ps.s.g src = some o) (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab)
    (hn : ab.perTurn = some n) (hl : ab.loy = none) (hs : ssOn s.cc.c.ps.s.g = false) (hw : R.actWhen o k s.pos s.cc.c.ps.s.g = true) :
    actBlocked R s (.act pl src k cs) = decide (n ≤ (s.acts.filter (· == (src, k))).length) := by
  simp [actBlocked, ho, ha, hn, hl, hs, hw]

theorem unlimited_free (R : Rules) (s : FC) (pl src k : Nat) (cs : List Nat) (o : GO) (ab)
    (ho : findBf s.cc.c.ps.s.g src = some o) (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab)
    (hn : ab.perTurn = none) (hl : ab.loy = none) (hs : ssOn s.cc.c.ps.s.g = false) (hw : R.actWhen o k s.pos s.cc.c.ps.s.g = true) :
    actBlocked R s (.act pl src k cs) = false := by
  simp [actBlocked, ho, ha, hn, hl, hs, hw]

/-- 602.5b: same source object as far as its abilities go (e.g. after a control change), same
activation record: same verdict -/
theorem blocked_same_obj (R : Rules) (s s' : FC) (pl src k : Nat) (cs : List Nat) (o o' : GO)
    (ho : findBf s.cc.c.ps.s.g src = some o) (ho' : findBf s'.cc.c.ps.s.g src = some o')
    (hab : abNow R.ab s'.cc.c.ps.s.g o'.p = abNow R.ab s.cc.c.ps.s.g o.p) (hacts : s'.acts = s.acts) (hs : ssOn s'.cc.c.ps.s.g = ssOn s.cc.c.ps.s.g) (hw : R.actWhen o' k s'.pos s'.cc.c.ps.s.g = R.actWhen o k s.pos s.cc.c.ps.s.g) :
    actBlocked R s' (.act pl src k cs) = actBlocked R s (.act pl src k cs) := by
  simp only [actBlocked, loyUsed, ho, ho', hab, hacts, hs, hw]

/-- 602.5c: recording an activation of another ability of the object does not count (unless both
are loyalty abilities, 606.3: see loy_once) -/
theorem other_ability_free (R : Rules) (s : FC) (pl src k k' : Nat) (cs : List Nat) (hk : k' ≠ k)
    (hl : ∀ o, findBf s.cc.c.ps.s.g src = some o → ((abNow R.ab s.cc.c.ps.s.g o.p)[k']?).any (fun a => a.loy.isSome) = false) :
    actBlocked R { s with acts := (src, k') :: s.acts } (.act pl src k cs) = actBlocked R s (.act pl src k cs) := by
  have e : ((src, k') :: s.acts).filter (· == (src, k)) = s.acts.filter (· == (src, k)) := by
    simp [List.filter_cons, hk]
  simp only [actBlocked]
  split
  · rename_i o ho
    have hu : loyUsed R { s with acts := (src, k') :: s.acts } o src = loyUsed R s o src := by
      simp only [loyUsed, List.any_cons, beq_self_eq_true, Bool.true_and, hl o ho, Bool.false_or]
    simp only [e, hu]
  · simp only [e]

/-- 602.5c: ... nor an activation of the same ability of another object -/
theorem other_object_free (R : Rules) (s : FC) (pl src src' k k' : Nat) (cs : List Nat) (hs : src' ≠ src) :
    actBlocked R { s with acts := (src', k') :: s.acts } (.act pl src k cs) = actBlocked R s (.act pl src k cs) := by
  have e : ((src', k') :: s.acts).filter (· == (src, k)) = s.acts.filter (· == (src, k)) := by
    simp [List.filter_cons, hs]
  have hu : ∀ o, loyUsed R { s with acts := (src', k') :: s.acts } o src = loyUsed R s o src := by
    intro o; simp [loyUsed, List.any_cons, hs]
  simp only [actBlocked, e, hu]

/-- 606.3 (R26, GAPS 322): once one of a permanent's loyalty abilities was activated this turn
(recorded in the loop's activation list, reset in the untap step), no loyalty ability of it can be
activated again this turn -/
theorem loy_once (R : Rules) (s : FC) (pl src k k' : Nat) (cs : List Nat) (o : GO) (ab ab' : Ab)
    (ho : findBf s.cc.c.ps.s.g src = some o) (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab)
    (hl : ab.loy.isSome = true) (hk : (src, k') ∈ s.acts) (ha' : (abNow R.ab s.cc.c.ps.s.g o.p)[k']? = some ab')
    (hl' : ab'.loy.isSome = true) : actBlocked R s (.act pl src k cs) = true := by
  have hu : loyUsed R s o src = true := by
    simp only [loyUsed, List.any_eq_true]
    exact ⟨(src, k'), hk, by simp [ha', hl']⟩
  simp [actBlocked, ho, ha, hl, hu]

/-- 606.3: before any loyalty ability of the permanent was activated this turn, the loyalty rule
blocks nothing (only a printed per-turn limit can) -/
theorem loy_first (R : Rules) (s : FC) (pl src k : Nat) (cs : List Nat) (o : GO) (ab : Ab)
    (ho : findBf s.cc.c.ps.s.g src = some o) (ha : (abNow R.ab s.cc.c.ps.s.g o.p)[k]? = some ab)
    (hn : ab.perTurn = none) (hu : loyUsed R s o src = false) (hs : ssOn s.cc.c.ps.s.g = false) (hw : R.actWhen o k s.pos s.cc.c.ps.s.g = true) : actBlocked R s (.act pl src k cs) = false := by
  simp [actBlocked, ho, ha, hn, hu, hs, hw]

/-- 606.4-606.6: a loyalty cost that would remove more loyalty counters than the permanent has
can't be paid: the activation does nothing -/
theorem loy_short (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab) (n : Int)
    (hf : findBf c.ps.s.g src = some o) (ha : (abil o)[k]? = some a) (hl : a.loy = some n)
    (hs : (o.p.loyalty : Int) + n < 0) : activate abil m c pl src k cs = c := by
  have hb : loyOK o a.loy = false := by simp [loyOK, hl]; omega
  unfold activate
  split
  · rfl
  · rw [hf]; dsimp only; unfold actBf; split
    · rfl
    · rw [ha]; dsimp only; split
      · rfl
      · rw [if_pos (by simp [hb])]

/-- 606.3: loyalty abilities are activated only at sorcery speed: outside the controller's own main
phase with an empty stack the activation does nothing -/
theorem loy_sorcery (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (ha : (abil o)[k]? = some a) (hl : a.loy.isSome = true)
    (ht : (m && (seatAllowed c.ps.s.g c.ps.active pl) && c.ps.s.stack.isEmpty) = false) : activate abil m c pl src k cs = c := by
  have hb : mayCast (a.sorc || a.loy.isSome) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false := by
    simp only [mayCast, hl, Bool.or_true, Bool.not_true, Bool.false_or]; exact ht
  unfold activate
  split
  · rfl
  · rw [hf]; dsimp only; unfold actBf; split
    · rfl
    · rw [ha]; dsimp only; rw [if_pos (by simp [hb])]

/-- 606.4: paying a loyalty cost puts/removes that many loyalty counters on the source (the
activation's board change on the source's loyalty) -/
theorem loyG_src (g : Game) (src : Nat) (n : Int) (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = src)
    (hz : o.zone = .battlefield) :
    { o with p := { o.p with loyalty := ((o.p.loyalty : Int) + loyAmt g src n).toNat } } ∈ (loyG g src (some n)).objs := by
  simp only [loyG_objs, onObj, List.mem_map]; exact ⟨o, ho, by simp [hi, hz]⟩

/-- 701.71a / 122.1: the loop's Prim.loy puts n loyalty counters on a present permanent -/
theorem prim_loy (src : Nat) (g : Game) (t n : Nat) (h : n ≠ 0) (hp : present g t = true) :
    prim src g (.loy t n) = stampSpecialCounter
      { onObj g t (fun o => { o with p := { o.p with loyalty := o.p.loyalty + n } }) with
        evs := g.evs ++ [.ctr t n, specialCounterPlacement g t .loyalty n] } t .loyalty := by
  simp [prim, h, hp]

end CR.ActLimit

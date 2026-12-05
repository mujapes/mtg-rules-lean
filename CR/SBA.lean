import CR.Window
/-!
# CR 704.5 — the state-based actions themselves, as an `SBASys` (Window.lean)

* 704.5a life ≤ 0 loses   * 704.5b drew from empty library loses   * 704.5c 10+ poison loses
* 704.5f toughness ≤ 0 dies   * 704.5g lethal damage dies   * 704.5h deathtouch damage dies
* 704.5i planeswalker with loyalty 0   * 704.5m Aura attached to nothing, to something gone,
         or to something illegal goes to the graveyard
* 704.5q plus-one and minus-one counters annihilate (measure counts counters too)
* 704.5n/p Equipment on illegal permanent, creature/battle attached: unattach (stays)
* 704.5k world rule: all worlds except the newest go; a tie for newest = all tied go
* 704.5s Saga at or past its final chapter, no chapter ability pending: sacrificed
* 704.5j legend rule: same name + same controller -> all but one go to the graveyard
* 704.3  all applicable SBAs happen simultaneously, then check again
Legend rule choice (704.5j "that player chooses"): modelled as keeping the lowest id;
the choice becomes a parameter when player choices are threaded (HOLES-FILLED.md).
Instance proves termination (measure: permanents + players still in the game), so
Window.sbaFix applies to the real 704 list.
-/
namespace CR.SB

structure Pl where
  life : Int
  poison : Nat
  drewEmpty : Bool
  lost : Bool
deriving DecidableEq, Repr

structure Perm where
  id : Nat
  ctrl : Nat
  tough : Int
  damage : Nat
  dt : Bool          -- dealt deathtouch damage since last check
  legend : Bool
  name : Nat
  pw : Bool := false          -- planeswalker
  loyalty : Nat := 0
  aura : Bool := false
  attached : Option Nat := none
  attachOK : Bool := true     -- what it is attached to satisfies its enchant restriction
  creatureOrBattle : Bool := false
  tapped : Bool := false
  power : Nat := 0
  worldTs : Option Nat := none   -- has had the world supertype since this time
  sagaFinal : Option Nat := none   -- Saga with chapter abilities: final chapter number
  lore : Nat := 0
  chapterPending : Bool := false   -- source of a chapter ability that triggered and has not left the stack
  plus : Nat := 0             -- plus-one counters
  minus : Nat := 0            -- minus-one counters
deriving DecidableEq, Repr

structure G where
  pls : List Pl
  bf  : List Perm

def loses (p : Pl) : Bool := !p.lost && (decide (p.life ≤ 0) || p.drewEmpty || decide (10 ≤ p.poison))

def dies (g : G) (o : Perm) : Bool :=
  decide (o.tough ≤ 0) || (decide (0 < o.tough) && (decide (o.tough ≤ o.damage) || o.dt)) ||
  (o.legend && g.bf.any fun o' => o'.legend && o'.name == o.name && o'.ctrl == o.ctrl && decide (o'.id < o.id)) ||
  (match o.worldTs with                                                  -- 704.5k
    | none => false
    | some t => g.bf.any fun x => x.id != o.id && (match x.worldTs with | some u => decide (t ≤ u) | none => false)) ||
  (match o.sagaFinal with                                                -- 704.5s
    | none => false
    | some f => decide (f ≤ o.lore) && !o.chapterPending) ||
  (o.pw && o.loyalty == 0) ||                                             -- 704.5i
  (o.aura && (match o.attached with                                       -- 704.5m
    | none => true
    | some t => !o.attachOK || !(g.bf.any fun x => x.id == t)))

def both (o : Perm) : Bool := decide (0 < o.plus) && decide (0 < o.minus)

/-- 704.5q: remove N of each, N = the smaller count. -/
def annihilate (o : Perm) : Perm :=
  { o with plus := o.plus - min o.plus o.minus, minus := o.minus - min o.plus o.minus }

def present (g : G) (t : Nat) : Bool := g.bf.any fun x => x.id == t

/-- 704.5n Equipment/Fortification on an illegal permanent, 704.5p creature or battle
 attached to something: becomes unattached, stays on the battlefield. (Auras: 704.5m.) -/
def unatt (g : G) (o : Perm) : Bool :=
  !o.aura && (match o.attached with
    | none => false
    | some t => !o.attachOK || o.creatureOrBattle || !present g t)

def chg (g : G) (o : Perm) : Bool := both o || unatt g o

def fixP (g : G) (o : Perm) : Perm :=
  let o1 := annihilate o
  if unatt g o then { o1 with attached := none } else o1

def applies (g : G) : Bool := g.pls.any loses || g.bf.any (dies g) || g.bf.any (chg g)

/-- 704.3: everything at once. -/
def step (g : G) : G :=
  if applies g then
    { pls := g.pls.map fun p => if loses p then { p with lost := true } else p,
      bf := (g.bf.filter fun o => !dies g o).map (fixP g) }
  else g

def w (o : Perm) : Nat := 1 + o.plus + o.minus + (if o.attached.isSome then 1 else 0)
def W (l : List Perm) : Nat := (l.map w).sum

theorem W_filter_le (l : List Perm) (q : Perm → Bool) : W (l.filter q) ≤ W l := by
  induction l with
  | nil => simp [W]
  | cons x xs ih => simp only [List.filter_cons]; split <;> simp_all [W] <;> omega

theorem W_filter_lt (l : List Perm) (q : Perm → Bool) (h : l.any (fun x => !q x) = true) : W (l.filter q) < W l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    have := W_filter_le xs q
    simp only [List.filter_cons]; by_cases hx : q x = true
    · have : xs.any (fun x => !q x) = true := by simp_all
      have := ih this; simp_all [W, w]
    · simp [hx, W, w] at *; omega

theorem w_fix (g : G) (o : Perm) : w (fixP g o) ≤ w o := by
  unfold fixP annihilate w; split <;> (cases o.attached <;> simp) <;> omega

theorem w_fix_lt (g : G) (o : Perm) (h : chg g o = true) : w (fixP g o) < w o := by
  unfold chg at h; unfold fixP
  by_cases hu : unatt g o = true
  · rw [if_pos hu]; unfold unatt at hu; unfold annihilate w
    cases ha : o.attached <;> simp_all <;> omega
  · rw [if_neg hu]; have hb : both o = true := by simp_all
    unfold annihilate w; simp only [both, Bool.and_eq_true, decide_eq_true_eq] at hb; cases o.attached <;> simp <;> omega

theorem W_map_le (g : G) (l : List Perm) : W (l.map (fixP g)) ≤ W l := by
  induction l with
  | nil => simp [W]
  | cons x xs ih => have := w_fix g x; simp_all [W]; omega

theorem W_map_lt (g : G) (l : List Perm) (h : l.any (chg g) = true) : W (l.map (fixP g)) < W l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    have h1 := w_fix g x; have h2 := W_map_le g xs
    by_cases hx : chg g x = true
    · have := w_fix_lt g x hx; simp [W] at *; omega
    · have : xs.any (chg g) = true := by simp_all
      have := ih this; simp [W] at *; omega

def μ (g : G) : Nat := W g.bf + (g.pls.filter fun p => !p.lost).length

theorem filter_lt {β} (l : List β) (q : β → Bool) (h : l.any (fun x => !q x) = true) :
    (l.filter q).length < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : q x = true
    · simp only [hx, if_true, List.length_cons]
      have : xs.any (fun x => !q x) = true := by simp_all
      have := ih this; omega
    · simp only [hx]; simp
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem live_le (ps : List Pl) :
    ((ps.map fun p => if loses p then { p with lost := true } else p).filter fun p => !p.lost).length
      ≤ (ps.filter fun p => !p.lost).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hl : loses p = true
    · simp only [hl, if_true]
      have : p.lost = false := by simp [loses] at hl; exact hl.1
      simp [this]; omega
    · simp only [hl]; simp; cases hp : p.lost <;> simp [hp] <;> omega

theorem live_lt (ps : List Pl) (h : ps.any loses = true) :
    ((ps.map fun p => if loses p then { p with lost := true } else p).filter fun p => !p.lost).length
      < (ps.filter fun p => !p.lost).length := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hl : loses p = true
    · simp only [hl, if_true]
      have : p.lost = false := by simp [loses] at hl; exact hl.1
      simp [this]; have := live_le ps; omega
    · simp only [hl]
      have h' : ps.any loses = true := by simp_all
      have := ih h'; simp; cases hp : p.lost <;> simp [hp] <;> omega

theorem dec (g : G) (h : applies g = true) : μ (step g) < μ g := by
  unfold μ step; rw [if_pos h]; simp only
  unfold applies at h
  have m1 := W_map_le g (g.bf.filter fun o => !dies g o)
  have f1 := W_filter_le g.bf (fun o => !dies g o)
  have l1 := live_le g.pls
  rcases Bool.or_eq_true _ _ |>.mp h with h | hc
  · rcases Bool.or_eq_true _ _ |>.mp h with hp | hb
    · have := live_lt g.pls hp; omega
    · have := W_filter_lt g.bf (fun o => !dies g o) (by simpa using hb); omega
  · by_cases hd : g.bf.any (dies g) = true
    · have := W_filter_lt g.bf (fun o => !dies g o) (by simpa using hd); omega
    · obtain ⟨o, ho, hb'⟩ := List.any_eq_true.mp hc
      have hk : (g.bf.filter fun o => !dies g o).any (chg g) = true :=
        List.any_eq_true.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp at hd; simp [hd o ho]⟩, hb'⟩
      have := W_map_lt g _ hk; omega

def sys : SBASys G where
  sba := step
  applies := applies
  μ := μ
  dec := dec
  idle := fun g h => by unfold step; rw [if_neg (by simp [h])]

/-! ## Consequences for every game state -/

/-- after the SBA loop, no player should still lose and no permanent should still die. -/
theorem settled (g : G) :
    (sbaFix sys g).pls.all (fun p => !loses p) = true ∧ (sbaFix sys g).bf.all (fun o => !dies (sbaFix sys g) o) = true := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro p hp; simpa using List.any_eq_false.mp this.1.1 p hp
  · intro o ho; simpa [sys] using List.any_eq_false.mp this.1.2 o ho

/-- 704.5j: after the loop, one player controls at most one legend of each name
(any two distinct ones would make the higher id die). -/
theorem legend_unique (g : G) (a b : Perm) (ha : a ∈ (sbaFix sys g).bf) (hb : b ∈ (sbaFix sys g).bf)
    (la : a.legend = true) (lb : b.legend = true) (hn : a.name = b.name) (hc : a.ctrl = b.ctrl) :
    ¬ a.id < b.id := by
  intro hlt
  have := (List.all_eq_true.mp (settled g).2) b hb
  have hd : dies (sbaFix sys g) b = true := by
    unfold dies; have : (sbaFix sys g).bf.any (fun o' => o'.legend && o'.name == b.name && o'.ctrl == b.ctrl && decide (o'.id < b.id)) = true :=
      List.any_eq_true.mpr ⟨a, ha, by simp [la, hn, hc, hlt]⟩
    simp [lb, this]
  simp [hd] at this

/-- 704.5q: after the loop no permanent has both plus and minus counters. -/
theorem counters_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, both o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp [chg] at this; simp [this.1]

/-- 704.5n/p: after the loop no Equipment, Fortification, creature or battle is attached illegally. -/
theorem attach_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, unatt (sbaFix sys g) o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp only [chg, Bool.or_eq_true, not_or, Bool.not_eq_true] at this; exact this.2

/-- 704.5k: after the loop at most one world permanent remains. -/
theorem world_unique (g : G) (a b : Perm) (ha : a ∈ (sbaFix sys g).bf) (hb : b ∈ (sbaFix sys g).bf)
    (hne : a.id ≠ b.id) (ta tb : Nat) (wa : a.worldTs = some ta) (wb : b.worldTs = some tb) : False := by
  have da := (List.all_eq_true.mp (settled g).2) a ha
  have db := (List.all_eq_true.mp (settled g).2) b hb
  rcases Nat.le_total ta tb with h | h
  · have : dies (sbaFix sys g) a = true := by
      unfold dies; rw [wa]; simp only
      have : (sbaFix sys g).bf.any (fun x => x.id != a.id && (match x.worldTs with | some u => decide (ta ≤ u) | none => false)) = true :=
        List.any_eq_true.mpr ⟨b, hb, by simp [wb, h, Ne.symm hne]⟩
      simp [this]
    simp [this] at da
  · have : dies (sbaFix sys g) b = true := by
      unfold dies; rw [wb]; simp only
      have : (sbaFix sys g).bf.any (fun x => x.id != b.id && (match x.worldTs with | some u => decide (tb ≤ u) | none => false)) = true :=
        List.any_eq_true.mpr ⟨a, ha, by simp [wa, h, hne]⟩
      simp [this]
    simp [this] at db

end CR.SB

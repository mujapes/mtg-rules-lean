import CR.Window
import CR.SBAP1
import CR.SBAP2
-- part 3 of CR.SBA (lines 303-510 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.SB

def loses (p : Pl) : Bool :=
  !p.lost && (decide (p.life ≤ 0) || p.drewEmpty || decide (10 ≤ p.poison) ||
    (p.commanderDamageLoses && p.cdm.any (fun e => decide (21 ≤ e.2))))


/-- 310.11/310.12a: player c has an opponent still in the game (a legal protector for c's Siege) -/
def hasOpp (g : G) (c : Nat) : Bool :=
  (List.range g.pls.length).any fun i => g.team c != g.team i && (g.pls[i]?).any fun p => !p.lost

def dies (g : G) (o : Perm) : Bool :=
  (o.isCreature && (decide (o.tough ≤ 0) || (decide (0 < o.tough) && (decide (o.tough ≤ o.damage) || o.dt) && !o.has Flag.indestr && !g.nodest o.id))) ||   -- 704.5f/g/h creatures only
  (o.isLegendary && g.bf.any fun o' => o'.isLegendary && sameNmVia g.nameClass o'.name o.name && o'.ctrl == o.ctrl && before g o' o) ||
  (match o.worldTs with                                                  -- 704.5k
    | none => false
    | some t => g.bf.any fun x => x.id != o.id && g.worldInRange o.ctrl x.ctrl && (match x.worldTs with | some u => decide (t ≤ u) | none => false)) ||
  (match o.sagaFinal with                                                -- 704.5s
    | none => false
    | some f => decide (f ≤ o.lore) && !o.chapterPending) ||
  (o.pw && o.loyalty == 0) ||                                             -- 704.5i
  (o.defense == 0 && (o.battleNS || (o.siege && !o.chapterPending))) ||        -- 704.5v Siege (pending trigger source stays); 122.1g non-Siege battle: unconditional
  (o.siege && !hasOpp g o.ctrl && !g.atkB.contains o.id) ||                                         -- 310.11/704.5x: no legal protector exists
  (o.aura && (match o.attached with                                       -- 704.5m, 303.4c/d
    | none => (match o.attachedPl with
        | none => true
        | some q => o.enchK != 4 || !((g.pls[q]?).any fun p => !p.lost) || g.shieldPl q o.id)
    | some t => t == o.id || !o.attachOK || (o.role && g.bf.any fun x => x.id != o.id && x.role && x.aura && x.attached == some t && x.ctrl == o.ctrl && (decide (o.ts < x.ts) || (o.ts == x.ts && decide (o.id < x.id)))) || g.shield t o.id || o.enchK == 4 || !(g.bf.any fun x => x.id == t && hostA o x)))   -- Creature and battle Auras are detached by 704.5p.

def both (o : Perm) : Bool := decide (0 < o.plus) && decide (0 < o.minus)

/-- 704.5q: remove N of each, N = the smaller count. -/
def annihilate (o : Perm) : Perm :=
  { o with plus := o.plus - min o.plus o.minus, minus := o.minus - min o.plus o.minus }

def present (g : G) (t : Nat) : Bool := g.bf.any fun x => x.id == t

/-- 704.5n/p: detach creatures and battles, including Auras. An Aura
that remains on the battlefield is checked again after detaching. -/
def unatt (g : G) (o : Perm) : Bool :=
  match o.attached with
  | none => o.attachedPl.isSome && (!o.aura || o.creatureOrBattle)
  | some t =>
    if o.aura then o.creatureOrBattle
    else t == o.id || !o.attachOK || g.shield t o.id || o.creatureOrBattle || !present g t

/-- 704.5r: more counters of the limited kind than its limit -/
def over (o : Perm) : Bool := match o.cap with | some n => decide (n < o.capped) | none => false

def chg (g : G) (o : Perm) : Bool := both o || unatt g o || over o

def fixP (g : G) (o : Perm) : Perm :=
  let o1 := { annihilate o with capped := match o.cap with | some n => min n o.capped | none => o.capped }
  -- 702.151b: a reconfigure permanent (always a creature card) is a creature again once unattached
  if unatt g o then { o1 with attached := none, attachedPl := none, creatureOrBattle := o1.creatureOrBattle || o1.reconf } else o1

def applies (g : G) : Bool := g.pls.any loses || g.bf.any (dies g) || g.bf.any (chg g)

/-- 704.3: everything at once. -/
def step (g : G) : G :=
  if applies g then
    { pls := g.pls.map fun p => if loses p then { p with lost := true } else p,
      bf := (g.bf.filter fun o => !dies g o).map (fixP g), team := g.team, nameClass := g.nameClass }
  else g

def w (o : Perm) : Nat :=
  1 + o.plus + o.minus + o.capped + (if o.attached.isSome then 1 else 0) +
    (if o.attachedPl.isSome then 1 else 0)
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
  unfold fixP; by_cases hu : unatt g o = true
  · rw [if_pos hu]; unfold annihilate w; cases o.cap <;> cases o.attached <;> cases o.attachedPl <;> (try simp) <;> omega
  · rw [if_neg hu]; unfold annihilate w; cases o.cap <;> cases o.attached <;> cases o.attachedPl <;> (try simp) <;> omega

theorem w_fix_lt (g : G) (o : Perm) (h : chg g o = true) : w (fixP g o) < w o := by
  unfold chg at h; unfold fixP
  by_cases hu : unatt g o = true
  · rw [if_pos hu]; unfold unatt at hu; unfold annihilate w
    cases ha : o.attached <;> cases hp : o.attachedPl <;> cases hc : o.cap <;> simp_all <;> omega
  · rw [if_neg hu]
    by_cases hb : both o = true
    · unfold annihilate w; simp only [both, Bool.and_eq_true, decide_eq_true_eq] at hb
      cases o.attached <;> cases o.cap <;> (try simp) <;> omega
    · have ho : over o = true := by simp_all
      unfold over at ho; unfold annihilate w
      cases hc : o.cap <;> simp_all <;> cases o.attached <;> (try simp) <;> omega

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

/-- 704.5k/801.12: after the loop no two world permanents remain within each other’s range. -/
theorem world_unique (g : G) (a b : Perm) (ha : a ∈ (sbaFix sys g).bf) (hb : b ∈ (sbaFix sys g).bf)
    (hne : a.id ≠ b.id) (ta tb : Nat) (wa : a.worldTs = some ta) (wb : b.worldTs = some tb)
    (ab : (sbaFix sys g).worldInRange a.ctrl b.ctrl = true)
    (ba : (sbaFix sys g).worldInRange b.ctrl a.ctrl = true) : False := by
  have da := (List.all_eq_true.mp (settled g).2) a ha
  have db := (List.all_eq_true.mp (settled g).2) b hb
  rcases Nat.le_total ta tb with h | h
  · have : dies (sbaFix sys g) a = true := by
      unfold dies; rw [wa]; simp only
      have : (sbaFix sys g).bf.any (fun x => x.id != a.id && (sbaFix sys g).worldInRange a.ctrl x.ctrl && (match x.worldTs with | some u => decide (ta ≤ u) | none => false)) = true :=
        List.any_eq_true.mpr ⟨b, hb, by simp [wb, h, ab, Ne.symm hne]⟩
      simp [this]
    simp [this] at da
  · have : dies (sbaFix sys g) b = true := by
      unfold dies; rw [wb]; simp only
      have : (sbaFix sys g).bf.any (fun x => x.id != b.id && (sbaFix sys g).worldInRange b.ctrl x.ctrl && (match x.worldTs with | some u => decide (tb ≤ u) | none => false)) = true :=
        List.any_eq_true.mpr ⟨a, ha, by simp [wa, h, ba, hne]⟩
      simp [this]
    simp [this] at db

end CR.SB

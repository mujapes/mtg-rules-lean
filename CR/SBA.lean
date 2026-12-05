import CR.Window
/-!
# CR 704.5 — the state-based actions themselves, as an `SBASys` (Window.lean)

* 704.5a life ≤ 0 loses   * 704.5b drew from empty library loses   * 704.5c 10+ poison loses
* 704.5f toughness ≤ 0 dies   * 704.5g lethal damage dies   * 704.5h deathtouch damage dies
* 704.5i planeswalker with loyalty 0   * 704.5m Aura attached to nothing, to something gone,
         or to something illegal goes to the graveyard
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
deriving DecidableEq, Repr

structure G where
  pls : List Pl
  bf  : List Perm

def loses (p : Pl) : Bool := !p.lost && (decide (p.life ≤ 0) || p.drewEmpty || decide (10 ≤ p.poison))

def dies (g : G) (o : Perm) : Bool :=
  decide (o.tough ≤ 0) || (decide (0 < o.tough) && (decide (o.tough ≤ o.damage) || o.dt)) ||
  (o.legend && g.bf.any fun o' => o'.legend && o'.name == o.name && o'.ctrl == o.ctrl && decide (o'.id < o.id)) ||
  (o.pw && o.loyalty == 0) ||                                             -- 704.5i
  (o.aura && (match o.attached with                                       -- 704.5m
    | none => true
    | some t => !o.attachOK || !(g.bf.any fun x => x.id == t)))

def applies (g : G) : Bool := g.pls.any loses || g.bf.any (dies g)

/-- 704.3: everything at once. -/
def step (g : G) : G :=
  if applies g then
    { pls := g.pls.map fun p => if loses p then { p with lost := true } else p,
      bf := g.bf.filter fun o => !dies g o }
  else g

def μ (g : G) : Nat := g.bf.length + (g.pls.filter fun p => !p.lost).length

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
  rcases Bool.or_eq_true _ _ |>.mp h with hp | hb
  · have := live_lt g.pls hp; have := List.length_filter_le (fun o => !dies g o) g.bf; omega
  · have := filter_lt g.bf (fun o => !dies g o) (by simpa using hb)
    have := live_le g.pls; omega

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
  · intro p hp; simpa using List.any_eq_false.mp this.1 p hp
  · intro o ho; simpa [sys] using List.any_eq_false.mp this.2 o ho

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

end CR.SB

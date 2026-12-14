import CR.GameValidP3
/-!
# W3 warm-up: proliferate on the machine (701.34a)

"Choose any number of permanents and/or players that have a counter, then give each one additional
counter of each kind that permanent or player already has." Counters on the machine: on a permanent
the fields plus (plus-one counters), minus (minus-one counters), loyalty, lore, defense, capped, and the kind-coded list ctrs
(122.1: shield, stun, level, keyword counters, ...); on a player poison (Pl.poison) and the kind-coded
Game.pctr (energy, rad, ...). The effect changes the chosen permanents in place (EffI.gen: no zone
change, same object), adds poison through Prim.poison and the player counters as bookkeeping.
-/
namespace CR.CovW3_W1b
open CR CR.Gm CR.GameValid

def inc1 (n : Nat) : Nat := if 0 < n then n + 1 else n

/-- the distinct kinds of a counter list -/
def ded : List Nat → List Nat
  | [] => []
  | a :: l => if a ∈ ded l then ded l else a :: ded l

theorem mem_ded (k : Nat) : ∀ l : List Nat, k ∈ ded l ↔ k ∈ l
  | [] => by simp [ded]
  | a :: l => by
    have ih := mem_ded k l
    unfold ded; split
    · rename_i h; rw [ih]; constructor
      · intro hk; exact List.mem_cons_of_mem _ hk
      · intro hk; rcases List.mem_cons.mp hk with rfl | hk
        · exact ih.mp h
        · exact hk
    · rw [List.mem_cons, List.mem_cons, ih]

theorem ded_nodup : ∀ l : List Nat, (ded l).Nodup
  | [] => by simp [ded]
  | a :: l => by
    unfold ded; split
    · exact ded_nodup l
    · rename_i h; exact List.nodup_cons.mpr ⟨h, ded_nodup l⟩

/-- one more counter of each kind the permanent has -/
def prolifP (p : SB.Perm) : SB.Perm :=
  { p with plus := inc1 p.plus, minus := inc1 p.minus, loyalty := inc1 p.loyalty, lore := inc1 p.lore,
           defense := inc1 p.defense, capped := inc1 p.capped, ctrs := p.ctrs ++ ded p.ctrs }

def prolifH (ps : List Nat) (_ : Game) (o : GO) : GO :=
  if ps.contains o.p.id && o.zone == .battlefield then { o with p := prolifP o.p } else o

theorem prolifH_kept (ps : List Nat) (g : Game) : Kept (prolifH ps g) := fun o => by
  unfold prolifH; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def prolifPl (qs : List Nat) (g : Game) : Game :=
  { g with pctr := fun q k => if qs.contains q then inc1 (g.pctr q k) else g.pctr q k }

/-- The proliferating player puts the intended poison recipient first among each
team's chosen players. Every chosen player still receives their other counter kinds. -/
def poisonRecipient (g : Game) (chosen : List Nat) (q : Nat) : Bool :=
  liveP g q && decide (0 < poisonV g q) &&
    !(chosen.any fun p => if shared g then teamOf g p == teamOf g q else p == q)

/-- 810.10a and 810.10d: the first chosen teammate can receive poison using the shared count. -/
theorem poisonRecipient_first (g : Game) (q : Nat) (hq : liveP g q = true)
    (hs : shared g = true) (hp : 0 < teamPoison g q) : poisonRecipient g [] q = true := by
  simp [poisonRecipient, poisonV, hq, hs, hp]

/-- 701.34b: once a chosen player represents a team, no later teammate receives poison. -/
theorem poisonRecipient_later (g : Game) (chosen : List Nat) (p q : Nat)
    (hs : shared g = true) (hp : p ∈ chosen)
    (ht : teamOf g p = teamOf g q) : poisonRecipient g chosen q = false := by
  have h : chosen.any (fun p => teamOf g p == teamOf g q) = true :=
    List.any_eq_true.mpr ⟨p, hp, by simp [ht]⟩
  simp [poisonRecipient, hs, h]

/-- Select all poison recipients before proposing any additional counters. -/
def poisonE : List Nat → (chosen : List Nat := []) → EffI
  | [], chosen => .prims 0 (chosen.reverse.map fun q => .poison q 1)
  | q :: rest, chosen => .look (fun g => if poisonRecipient g chosen q then 1 else 0)
      (fun b => poisonE rest (if b = 1 then q :: chosen else chosen))

/-- A poisoned team represented by one chosen player gets one poison proposal. -/
theorem poisonE_single_teammate (g : Game) (q : Nat) (hq : liveP g q = true)
    (hs : shared g = true) (hp : 0 < teamPoison g q) :
    (poisonE [q]).run g = (EffI.prims 0 [.poison q 1]).run g := by
  simp [poisonE, EffI.run, poisonRecipient_first g q hq hs hp]

/-- A later teammate leaves the pending poison recipients unchanged. -/
theorem poisonE_skip_teammate (g : Game) (chosen rest : List Nat) (p q : Nat)
    (hs : shared g = true) (hp : p ∈ chosen)
    (ht : teamOf g p = teamOf g q) :
    (poisonE (q :: rest) chosen).run g = (poisonE rest chosen).run g := by
  simp [poisonE, EffI.run, poisonRecipient_later g chosen p q hs hp ht]

/-- 701.34a: proliferate with the chosen permanents ps and players qs -/
def proliferateE (ps qs : List Nat) : EffI :=
  .seq (.gen (prolifH ps) (prolifPl qs) (prolifH_kept ps) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)) (poisonE qs)

/-- THEOREM (701.34a): each chosen permanent on the battlefield gets one more counter of each kind it
has (prolif_kinds) as the same object (no zone change); every other object is unchanged (prolif_other) -/
theorem prolif_perm (ps qs : List Nat) (g : Game) (o : GO) (ho : o ∈ g.objs)
    (h : (ps.contains o.p.id && o.zone == .battlefield) = true) :
    prolifH ps g o ∈ (genRun (prolifH ps) (prolifPl qs) g).objs ∧ (prolifH ps g o).p = prolifP o.p ∧
      (prolifH ps g o).zone = o.zone := by
  refine ⟨List.mem_map_of_mem ho, ?_, (prolifH_kept ps g o).2.1⟩
  unfold prolifH; rw [if_pos h]

theorem prolif_kinds (p : SB.Perm) :
    ((prolifP p).plus = if 0 < p.plus then p.plus + 1 else 0) ∧ ((prolifP p).minus = if 0 < p.minus then p.minus + 1 else 0) ∧
    ((prolifP p).loyalty = if 0 < p.loyalty then p.loyalty + 1 else 0) ∧ ((prolifP p).lore = if 0 < p.lore then p.lore + 1 else 0) ∧
    ((prolifP p).defense = if 0 < p.defense then p.defense + 1 else 0) ∧
    ((prolifP p).ctrs = p.ctrs ++ ded p.ctrs ∧ (ded p.ctrs).Nodup ∧ ∀ k, k ∈ ded p.ctrs ↔ k ∈ p.ctrs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ded_nodup p.ctrs, fun k => mem_ded k p.ctrs⟩
  all_goals (simp only [prolifP, inc1]; split <;> omega)

/-- THEOREM (701.34a): a permanent not chosen (or not on the battlefield) is unchanged -/
theorem prolif_other (ps : List Nat) (g : Game) (o : GO) (h : (ps.contains o.p.id && o.zone == .battlefield) = false) :
    prolifH ps g o = o := by
  unfold prolifH; rw [if_neg (by rw [h]; decide)]

/-- THEOREM (701.34a): each chosen player gets one more counter of each kind they have (player
counters Game.pctr); other players' counters are unchanged -/
theorem prolif_player (qs : List Nat) (g : Game) (q k : Nat) :
    (prolifPl qs g).pctr q k = if qs.contains q then (if 0 < g.pctr q k then g.pctr q k + 1 else 0) else g.pctr q k := by
  simp only [prolifPl, inc1]; split <;> (try split) <;> omega

end CR.CovW3_W1b

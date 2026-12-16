import CR.GameValidP3
import CR.PlayerCtrGame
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

private def stampProlifObject (o : GO) (g : Game) : Game :=
  if (entryCounterKinds o.p).isEmpty then g else
    { g with fresh := g.fresh + 1, ext := entryCounterExt { o.p with ts := g.fresh } g.ext }

private def supportedPlayerKinds (g : Game) (pl : Nat) : List Nat :=
  [PK.energy, PK.ticket, PK.experience, PK.rad].filter (fun k => g.pctr pl k != 0)

def prolifBook (ps qs : List Nat) (g : Game) : Game :=
  let objects := g.objs.filter (fun o => ps.contains o.p.id && onBf o)
  let stamped := objects.foldl (fun state o => stampProlifObject o state) (prolifPl qs g)
  qs.eraseDups.foldl (fun state pl => stampPlayerKinds state pl (supportedPlayerKinds g pl)) stamped

private theorem foldBook {α : Type} (f : Game → α → Game) (h : ∀ x, BookOnly (fun g => f g x)) :
    ∀ (items : List α), BookOnly (fun g => items.foldl f g)
  | [], _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | x :: rest, g => by
    have first := h x g
    have later := foldBook f h rest (f g x)
    exact ⟨later.1.trans first.1, Nat.le_trans first.2.1 later.2.1,
      later.2.2.1.trans first.2.2.1, later.2.2.2.1.trans first.2.2.2.1,
      later.2.2.2.2.trans first.2.2.2.2⟩

theorem prolifBook_keeps (ps qs : List Nat) : BookOnly (prolifBook ps qs) := by
  intro g
  let selected := g.objs.filter (fun o => ps.contains o.p.id && onBf o)
  let stamped := selected.foldl (fun state o => stampProlifObject o state) (prolifPl qs g)
  have objects := foldBook (fun state o => stampProlifObject o state)
    (fun o state => by
      unfold stampProlifObject
      split
      · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
      · exact ⟨rfl, Nat.le_succ _, rfl, rfl, rfl⟩)
    selected (prolifPl qs g)
  have players := foldBook (fun state pl => stampPlayerKinds state pl (supportedPlayerKinds g pl))
    (fun pl state => by
      unfold stampPlayerKinds
      split
      · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
      · exact ⟨rfl, Nat.le_succ _, rfl, rfl, rfl⟩)
    qs.eraseDups stamped
  exact ⟨players.1.trans objects.1, Nat.le_trans objects.2.1 players.2.1,
    players.2.2.1.trans objects.2.2.1, players.2.2.2.1.trans objects.2.2.2.1,
    players.2.2.2.2.trans objects.2.2.2.2⟩

/-- Proliferating one selected permanent renews the timestamp of every counter kind on it. -/
theorem prolifBook_one_object (g : Game) (id : Nat) (o : GO)
    (selected : g.objs.filter (fun x => [id].contains x.p.id && onBf x) = [o])
    (key : Int) (present : key ∈ entryCounterKinds o.p) :
    (prolifBook [id] [] g).fresh = g.fresh + 1 ∧
      [Int.ofNat o.p.id, key, Int.ofNat g.fresh] ∈ (prolifBook [id] [] g).ext counterStampTag := by
  have nonempty : (entryCounterKinds o.p).isEmpty = false := by
    cases h : entryCounterKinds o.p <;> simp_all
  have changed : prolifBook [id] [] g =
      { prolifPl [] g with
        fresh := g.fresh + 1, ext := entryCounterExt { o.p with ts := g.fresh } g.ext } := by
    simp only [prolifBook, selected, List.eraseDups_nil, List.foldl_nil, List.foldl_cons,
      stampProlifObject, nonempty, Bool.false_eq_true, if_false]
    rfl
  rw [changed]
  exact ⟨rfl, entryCounterExt_record { o.p with ts := g.fresh } g.ext key present⟩

/-- The proliferating player puts the intended poison recipient first among each
team's chosen players. Every chosen player still receives their other counter kinds. -/
def poisonRecipient (g : Game) (chosen : List Nat) (q : Nat) : Bool :=
  liveP g q && playerPoisoned g q &&
    !(chosen.any fun p => if sharedPoison g then teamOf g p == teamOf g q else p == q)

/-- 810.10a and 810.10d: the first chosen teammate can receive poison using the shared count. -/
theorem poisonRecipient_first (g : Game) (q : Nat) (hq : liveP g q = true)
    (hs : sharedPoison g = true) (hp : 0 < teamPoison g q) : poisonRecipient g [] q = true := by
  simp [poisonRecipient, playerPoisoned, playerHasCounter, playerCounterCount, poisonV, hq, hs, hp]

/-- 701.34b: once a chosen player represents a team, no later teammate receives poison. -/
theorem poisonRecipient_later (g : Game) (chosen : List Nat) (p q : Nat)
    (hs : sharedPoison g = true) (hp : p ∈ chosen)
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
    (hs : sharedPoison g = true) (hp : 0 < teamPoison g q) :
    (poisonE [q]).run g = (EffI.prims 0 [.poison q 1]).run g := by
  simp [poisonE, EffI.run, poisonRecipient_first g q hq hs hp]

/-- A later teammate leaves the pending poison recipients unchanged. -/
theorem poisonE_skip_teammate (g : Game) (chosen rest : List Nat) (p q : Nat)
    (hs : sharedPoison g = true) (hp : p ∈ chosen)
    (ht : teamOf g p = teamOf g q) :
    (poisonE (q :: rest) chosen).run g = (poisonE rest chosen).run g := by
  simp [poisonE, EffI.run, poisonRecipient_later g chosen p q hs hp ht]

/-- 701.34a: proliferate with the chosen permanents ps and players qs -/
def proliferateE (ps qs : List Nat) : EffI :=
  .seq (.gen (prolifH ps) (prolifBook ps qs) (prolifH_kept ps) (prolifBook_keeps ps qs)) (poisonE qs)

/-- THEOREM (701.34a): each chosen permanent on the battlefield gets one more counter of each kind it
has (prolif_kinds) as the same object (no zone change); every other object is unchanged (prolif_other) -/
theorem prolif_perm (ps qs : List Nat) (g : Game) (o : GO) (ho : o ∈ g.objs)
    (h : (ps.contains o.p.id && o.zone == .battlefield) = true) :
    prolifH ps g o ∈ (genRun (prolifH ps) (prolifBook ps qs) g).objs ∧ (prolifH ps g o).p = prolifP o.p ∧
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

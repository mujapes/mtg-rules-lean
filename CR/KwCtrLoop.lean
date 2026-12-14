import CR.EntersLoop
/-!
# 702.77 reinforce, 702.107 outlast, 702.115 ingest, 702.156 ravenous on the loop (R28)

Each keyword is an ordinary loop object: an activated ability (`Gm.Ab`), a trigger pattern (`GPat`
read by the loop's trigger collection) or an effect (`EffI`) run by the resolving stack object, so
every whole-game theorem covers them. No card names; everything holds for all states.
* 702.107a outlast [cost] = "[Cost], {T}: put a +1/+1 counter on this creature. Activate only as a
  sorcery": `outAb` (tap cost, 602.5d sorcery timing), effect `outE` (outlast_run: one counter,
  one counter event, 122.6; a source no longer on the battlefield: nothing, 608.2b)
* 702.77a reinforce N [cost] = "[Cost], discard this card: put N +1/+1 counters on target
  creature": the effect `reinE` (reinforce_run); activation from the hand with a discard cost is
  GAPS 334
* 702.115a ingest = "whenever this creature deals combat damage to a player, that player exiles
  the top card of their library": `ingPat` (combat damage events from this object only: noncombat
  damage, another source: no trigger), effect `ingE` (the top card, i.e. the first library card of
  the loop's object order, goes to exile as a new object: ingest_top); 702.115b one trigger per
  instance (one pattern per instance)
* 702.156a ravenous = "this permanent enters with X +1/+1 counters" (a 614.1c/614.12 entry
  replacement: Game.entP1, so the resolving spell ENTERS with them, ravenous_enters) and "when this
  permanent enters, if X is 5 or more, draw a card" (603.4 intervening if: `ravE`, ravenous_draw /
  ravenous_small)
-/
namespace CR.KwCtrLoop
open CR CR.Gm CR.GameValid CR.GameValidStack

/-! ## 702.107 outlast, 702.77 reinforce -/

def outAb (cost : Cost) : Ab := { mana := cost, tapC := true, sorc := true }

theorem outAb_tap (cost : Cost) : (outAb cost).tapC = true ∧ (outAb cost).sorc = true := ⟨rfl, rfl⟩

def outE (src : Nat) : EffI := .prims src [.plus src 1]

/-- THEOREM (702.107a, 122.6): outlast puts one +1/+1 counter on its source while that is on the
battlefield, with one counter event -/
theorem outlast_run (src : Nat) (g : Game) (h : present g src = true) :
    (outE src).run g = stampSpecialCounter
      { onObj g src (fun o => { o with p := { o.p with plus := o.p.plus + 1 } }) with
        evs := g.evs ++ [.ctr src 1, specialCounterPlacement g src .plus 1] } src .plus := by
  simp [outE, EffI.run, runPrims, prim, h]

/-- 608.2b: the source has left the battlefield: nothing happens -/
theorem outlast_gone (src : Nat) (g : Game) (h : present g src = false) : (outE src).run g = g := by
  simp [outE, EffI.run, runPrims, prim, h]

def reinE (src t N : Nat) : EffI := .prims src [.plus t N]

/-- THEOREM (702.77a): reinforce N puts N +1/+1 counters on the target creature (if it is still
there and N > 0) -/
theorem reinforce_run (src t N : Nat) (g : Game) (h : present g t = true) (hN : N ≠ 0) :
    (reinE src t N).run g = stampSpecialCounter
      { onObj g t (fun o => { o with p := { o.p with plus := o.p.plus + N } }) with
        evs := g.evs ++ [.ctr t N, specialCounterPlacement g t .plus N] } t .plus := by
  simp [reinE, EffI.run, runPrims, prim, h, hN]

/-! ## 702.115 ingest -/

def ingPat : GPat := fun o e => match e with
  | .dmgPl src _ _ true => src == o.p.id
  | _ => false

theorem ingPat_combat (o : GO) (pl n : Nat) : ingPat o (.dmgPl o.p.id pl n true) = true := by simp [ingPat]

theorem ingPat_noncombat (o : GO) (src pl n : Nat) : ingPat o (.dmgPl src pl n false) = false := rfl

theorem ingPat_other (o : GO) (src pl n : Nat) (h : src ≠ o.p.id) : ingPat o (.dmgPl src pl n true) = false := by
  simp [ingPat, h]

/-- "that player exiles the top card of their library" -/
def ingE (pl : Nat) : EffI := .first (isZ .library pl) .exile

theorem firstTo_find (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event),
    firstTo q z f l = some r → ∃ o, l.find? q = some o ∧ ∃ x ∈ r.1, x.p.id = f ∧ x.zone = z ∧ x.p.name = o.p.name
  | [], _, h => by simp [firstTo] at h
  | x :: xs, r, h => by
    simp only [firstTo] at h
    split at h
    · cases h
      exact ⟨x, by simp [List.find?, *], _, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨o, ho, y, hy, h1⟩ := firstTo_find q z f xs r' hr'
      exact ⟨o, by simp [List.find?, *], y, List.mem_cons_of_mem _ hy, h1⟩

theorem firstTo_some (q : GO → Bool) (z : Zone) (f : Nat) (o : GO) : ∀ (l : List GO),
    l.find? q = some o → ∃ y, firstTo q z f l = some y
  | [], h => by simp at h
  | a :: as, h => by
    simp only [firstTo]
    by_cases hq : q a = true
    · rw [if_pos hq]; exact ⟨_, rfl⟩
    · rw [if_neg hq]
      have h' : as.find? q = some o := by simpa [List.find?, hq] using h
      obtain ⟨y, hy⟩ := firstTo_some q z f o as h'
      exact ⟨_, by rw [hy]; rfl⟩

theorem ingQ (pl : Nat) :
    (fun o : GO => o.zone != .stack && (nbfx .exile o && isZ .library pl o)) = isZ .library pl := by
  funext o; unfold isZ nbfx fixd nbf
  generalize (holderOf o == pl) = b; generalize o.token = c; generalize o.p.nontrad = d; generalize o.p.nonperm = e
  cases o.zone <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- THEOREM (702.115a, 401.1): ingest exiles the TOP card of that player's library: whenever the
library has a card, the exiled object (a new object, the next id) is the top card (Dig.topOf) -/
theorem ingest_top (pl : Nat) (g : Game) (o : GO) (ht : Dig.topOf g pl = some o) :
    ∃ x ∈ ((ingE pl).run g).objs, x.p.id = g.fresh ∧ x.zone = .exile ∧ x.p.name = o.p.name := by
  simp only [ingE, EffI.run]
  rw [if_neg (by simp), ingQ]
  unfold moveFirst; split
  · rename_i hr
    obtain ⟨y, hy⟩ := firstTo_some (isZ .library pl) .exile g.fresh o g.objs ht
    rw [hr] at hy; cases hy
  · rename_i r hr
    obtain ⟨o', ho', x, hx, h1⟩ := firstTo_find _ .exile g.fresh g.objs r hr
    unfold Dig.topOf at ht; rw [ht] at ho'; cases ho'
    exact ⟨x, hx, h1⟩

/-- an empty library: nothing is exiled -/
theorem ingest_empty (pl : Nat) (g : Game) (ht : Dig.topOf g pl = none) : (ingE pl).run g = g := by
  simp only [ingE, EffI.run]
  rw [if_neg (by simp), ingQ]
  unfold moveFirst; split
  · exact StickerClock.renewSelected_same _ _ _ _ rfl
  · rename_i r hr
    obtain ⟨o', ho', _⟩ := firstTo_find _ .exile g.fresh g.objs r hr
    unfold Dig.topOf at ht; rw [ht] at ho'; cases ho'

/-! ## 702.156 ravenous -/

/-- THEOREM (702.156a, 614.12, 107.3m): a ravenous permanent spell for which the entry replacement
in force gives X counters (Game.entP1 = X) enters with X +1/+1 counters: not put on afterwards -/
theorem ravenous_enters (g : Game) (t : Nat) (o : GO) (X : Nat)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hx : g.entP1 o = X) :
    ∃ n ∈ (moveStackObj g t .battlefield).objs, n.p.id = g.fresh ∧ n.zone = .battlefield ∧ n.p.plus = X := by
  obtain ⟨n, hn, h1, h2, h4⟩ := EntersLoop.stack_enters_plus g t o hf
  exact ⟨n, hn, h1, h2, h4.trans hx⟩

/-- 702.156a + 603.4: the enters trigger's effect: draw a card if X is 5 or more -/
def ravE (pl X : Nat) : EffI := if 5 ≤ X then .draw pl else .prims 0 []

theorem ravenous_draw (pl X : Nat) (h : 5 ≤ X) : ravE pl X = .draw pl := by simp [ravE, h]

theorem ravenous_small (pl X : Nat) (g : Game) (h : X < 5) : (ravE pl X).run g = g := by
  simp [ravE, show ¬ 5 ≤ X by omega, EffI.run, runPrims]

end CR.KwCtrLoop

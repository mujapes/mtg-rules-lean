import CR.GameTurn
import CR.Turn
/-!
# Turn loop on the combined game (500.1, 502.3, 504.1, 514.2, 704.5b input)

* 504.1  draw step: the active player draws a card (top = first library object they own,
         in list order); 400.7 the card becomes a new object (fresh id) + zone event
* 704.5b drawing from an empty library sets `drewEmpty` (the SBA then makes them lose)
* `enter`: the turn-based action performed when a step begins; `tick` = advance + enter.
Totality: `tick` is a total function on every (position, game) pair.
-/
namespace CR.Gm
open CR

def isLib (ap : Nat) (o : GO) : Bool := o.zone == .library && holderOf o == ap

def drawL (ap f : Nat) : List GO → Option (List GO × Event)
  | [] => none
  | o :: os =>
    if isLib ap o then some ({ o with zone := .hand, p := ({ o.p with id := f, ctrl := zctl o .hand, ts := f }).reborn } :: os, .zone o.p.id f .library .hand)
    else (drawL ap f os).map fun r => (o :: r.1, r.2)

def drawG (ap : Nat) (g : Game) : Game :=
  match drawL ap g.fresh g.objs with
  | none => { g with pls := g.pls.modify ap fun p => { p with drewEmpty := true } }
  | some r => drawEvG ap { g with objs := r.1, fresh := g.fresh + 1, evs := g.evs ++ [r.2] }   -- R36 GAPS 345

theorem drawL_length (ap f : Nat) : ∀ (l : List GO) r, drawL ap f l = some r → r.1.length = l.length
  | [], _, h => by simp [drawL] at h
  | o :: os, r, h => by
    unfold drawL at h
    split at h
    · cases h; simp
    · cases hd : drawL ap f os with
      | none => simp [hd] at h
      | some r' => simp [hd] at h; subst h; simp [drawL_length ap f os r' hd]

theorem drawL_event (ap f : Nat) : ∀ (l : List GO) r, drawL ap f l = some r → ∃ old, r.2 = .zone old f .library .hand
  | [], _, h => by simp [drawL] at h
  | o :: os, r, h => by
    unfold drawL at h
    split at h
    · cases h; exact ⟨_, rfl⟩
    · cases hd : drawL ap f os with
      | none => simp [hd] at h
      | some r' => simp [hd] at h; subst h; exact drawL_event ap f os r' hd

theorem drawL_none (ap f : Nat) : ∀ l : List GO, drawL ap f l = none → ∀ o ∈ l, isLib ap o = false
  | [], _, o, ho => by simp at ho
  | o :: os, h, o', ho => by
    unfold drawL at h
    split at h
    · simp at h
    · rename_i hl
      cases hd : drawL ap f os with
      | none =>
        simp at ho; rcases ho with rfl | ho
        · simpa using hl
        · exact drawL_none ap f os hd o' ho
      | some _ => simp [hd] at h

/-- 504.1: a draw never changes how many objects exist -/
theorem draw_count (ap : Nat) (g : Game) : (drawG ap g).objs.length = g.objs.length := by
  unfold drawG; split
  · rfl
  · rename_i r h; exact drawL_length ap _ _ r h

/-- 504.1 + 400.7 + 121.1 (R36): a successful draw emits one library→hand event with the fresh id, then the draw event -/
theorem draw_one_event (ap : Nat) (g : Game) (r) (h : drawL ap g.fresh g.objs = some r) :
    ∃ old, (drawG ap g).evs = g.evs ++ [.zone old g.fresh .library .hand, Gm.drawEv ap] := by
  obtain ⟨old, he⟩ := drawL_event ap _ _ r h
  exact ⟨old, by simp [drawG, Gm.drawEvG, h, he]⟩

/-- 704.5b input: with no card in their library, the player is flagged -/
theorem draw_empty (ap : Nat) (g : Game) (h : ∀ o ∈ g.objs, isLib ap o = false) :
    drawG ap g = { g with pls := g.pls.modify ap fun p => { p with drewEmpty := true } } := by
  unfold drawG
  cases hd : drawL ap g.fresh g.objs with
  | none => rfl
  | some r =>
    exfalso
    have : ∀ (l : List GO), (∀ o ∈ l, isLib ap o = false) → drawL ap g.fresh l = none := by
      intro l; induction l with
      | nil => intro; rfl
      | cons o os ih => intro hl; simp [drawL, hl o (by simp), ih (fun x hx => hl x (by simp [hx]))]
    rw [this _ h] at hd; cases hd

/-- turn-based action when a step begins -/
def enter (p : TurnPos) (g : Game) : Game :=
  match p.step with
  | .untap => untapStepG p.active g
  | .draw => drawG p.active g
  | .cleanup => cleanupG g
  | _ => g

/-- one step forward: 500.1 order (Turn.advance) then the new step's turn-based action -/
def tick (n : Nat) (attacked : Bool) (pg : TurnPos × Game) : TurnPos × Game :=
  let p := advance n attacked pg.1
  (p, enter p pg.2)

/-- entering the untap step: each of the (new) active player's permanents without a stun counter
is untapped (122.1d: a stunned one stays tapped) -/
theorem tick_untap (n : Nat) (a : Bool) (pg : TurnPos × Game) (h : (tick n a pg).1.step = .untap) :
    (tick n a pg).2.objs = pg.2.objs.map (untapGO (tick n a pg).1.active) ∧
    ∀ o ∈ pg.2.objs, onBf o = true → o.p.ctrl = (tick n a pg).1.active →
      o.p.ctrs.contains SB.CK.stun = false → (untapGO (tick n a pg).1.active o).p.tapped = false := by
  refine ⟨?_, fun o _ hb hc hs => ap_untapped _ o hb hc hs⟩
  simp only [tick] at *
  simp only [enter, h]
  rfl

/-- entering cleanup: no damage remains -/
theorem tick_cleanup (n : Nat) (a : Bool) (pg : TurnPos × Game) (h : (tick n a pg).1.step = .cleanup) :
    ∀ o ∈ (tick n a pg).2.objs, onBf o = true → o.p.damage = 0 := by
  simp only [tick] at *
  simp only [enter, h]
  exact cleanup_no_damage _

/-- no step's turn-based action creates or destroys objects -/
theorem tick_count (n : Nat) (a : Bool) (pg : TurnPos × Game) :
    (tick n a pg).2.objs.length = pg.2.objs.length := by
  simp only [tick, enter]
  split <;> simp [untapStepG, cleanupG, draw_count]

end CR.Gm

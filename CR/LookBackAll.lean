import CR.LookBack
/-!
# 603.10b-g: the other look-back events (R24, GAPS 318)

R24 hub edit (Events + GameTrig.looksBack): six event kinds added below everything, each looking
back in time in the loop's trigger check (`fires`/`collect` read the game before the event):
* 603.10b a permanent phases out (`phasedOut`)
* 603.10c an object becomes unattached (`unattached`)
* 603.10d a player loses control of an object (`ctlLost`)
* 603.10e a spell is countered (`countered`)
* 603.10f a player loses the game (`lost`)
* 603.10g a player planeswalks away from a plane (`planeswalkAway`)
`lb_iff` is the complete list: an event looks back exactly when 603.10a-g says so.
What is still open (GAPS 318): the loop's board operations do not yet EMIT these six events
(layer-2 recomputation, SBA unattaching, countering, losing, phasing and planeswalking change
the board without them); the look-back rule for them is complete once they are emitted.
-/
namespace CR.LookBackAll
open CR CR.Gm CR.LookBack

theorem phase_back (o : Nat) : looksBack (.phasedOut o) = true := rfl
theorem unattach_back (o h : Nat) : looksBack (.unattached o h) = true := rfl
theorem ctl_back (o p : Nat) : looksBack (.ctlLost o p) = true := rfl
theorem countered_back (s : Nat) : looksBack (.countered s) = true := rfl
theorem lost_back (p : Nat) : looksBack (.lost p) = true := rfl
theorem pwalk_back (p : Nat) : looksBack (.planeswalkAway p) = true := rfl

/-- 603.10a-g: the complete list of events that look back -/
theorem lb_iff (e : Event) : looksBack e = true ↔
    (∃ a b f t, e = .zone a b f t ∧ (f = .battlefield ∨ f = .graveyard ∨ ((t = .hand ∨ t = .library) ∧ publicZ f = true))) ∨
    (∃ o, e = .phasedOut o) ∨ (∃ o h, e = .unattached o h) ∨ (∃ o p, e = .ctlLost o p) ∨
    (∃ s, e = .countered s) ∨ (∃ p, e = .lost p) ∨ (∃ p, e = .planeswalkAway p) := by
  cases e with
  | zone a b f t =>
    simp only [looksBack, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]
    constructor
    · intro h; exact Or.inl ⟨a, b, f, t, rfl, h⟩
    · rintro (⟨a', b', f', t', he, h⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩) <;>
        first | (cases he; exact h) | cases he
  | phasedOut o => simp [looksBack]
  | unattached o h => simp [looksBack]
  | ctlLost o p => simp [looksBack]
  | countered s => simp [looksBack]
  | lost p => simp [looksBack]
  | planeswalkAway p => simp [looksBack]
  | _ => simp [looksBack]

/-- 603.10b-g: triggers on these events see the game as it was just before -/
theorem fires_listed (abil : GO → List GPat) (pre post : Game) (e : Event)
    (h : (∃ o, e = .phasedOut o) ∨ (∃ o h, e = .unattached o h) ∨ (∃ o p, e = .ctlLost o p) ∨
      (∃ s, e = .countered s) ∨ (∃ p, e = .lost p) ∨ (∃ p, e = .planeswalkAway p)) :
    fires abil pre post e = fires abil pre pre e :=
  fires_back abil pre post e ((lb_iff e).2 (Or.inr h)) (by
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)

/-- 603.10c: e.g. an Aura's "when this becomes unattached" sees the permanents as they were -/
theorem unattach_reads_pre (abil : GO → List GPat) (pre post : Game) (o h : Nat) :
    fires abil pre post (.unattached o h) = fires abil pre pre (.unattached o h) :=
  fires_back abil pre post _ rfl rfl

/-- 603.10d: "whenever you lose control of" reads the old controller's board -/
theorem ctl_reads_pre (abil : GO → List GPat) (pre post : Game) (o p : Nat) :
    fires abil pre post (.ctlLost o p) = fires abil pre pre (.ctlLost o p) :=
  fires_back abil pre post _ rfl rfl

/-- 603.10: everything else looks forward, e.g. damage, counters, taps, casting -/
theorem dmg_forward (s t n : Nat) : looksBack (.dmgObj s t n) = false := rfl
theorem cast_forward (s n c : Nat) : looksBack (.cast s n c) = false := rfl

end CR.LookBackAll

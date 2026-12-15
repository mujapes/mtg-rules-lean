import CR.GameTrig
/-!
# 603.10a: which events look back in time (R23, GAPS 318)

R23 hub edit (GameTrig.looksBack): the loop's trigger check (`fires`, `collect`) reads the game
BEFORE the event for every zone event 603.10a lists: leaving the battlefield (sacrifice included:
it is a battlefield zone event), a card leaving a graveyard, and an object that all players can
see (a public zone, 400.2) put into a hand or library. Every other zone event (casting from hand,
a land played, a card drawn) reads the game after it (603.2/603.6a: "look forward").
Still open (GAPS 318): control loss, becoming unattached and phasing out (603.10a/b) have no event.
-/
namespace CR.LookBack
open CR CR.Gm

theorem leave_bf (a b : Nat) (to : Zone) : looksBack (.zone a b .battlefield to) = true := rfl

/-- 603.10a: a card leaving a graveyard looks back -/
theorem leave_gy (a b : Nat) (to : Zone) : looksBack (.zone a b .graveyard to) = true := by
  simp [looksBack]

/-- 603.10a: an object all players can see put into a hand or library looks back -/
theorem public_to_hidden (a b : Nat) (frm to : Zone) (hp : publicZ frm = true)
    (ht : to = .hand ∨ to = .library) : looksBack (.zone a b frm to) = true := by
  rcases ht with rfl | rfl <;> simp [looksBack, hp]

/-- the private zones: hand and library are not public -/
theorem hidden_not_public (z : Zone) (h : z = .hand ∨ z = .library) : publicZ z = false := by
  rcases h with rfl | rfl <;> rfl

/-- 603.6a: an object leaving a hand or library (drawn, cast, played, put onto the battlefield)
looks forward: triggers see the game after the event -/
theorem hidden_forward (a b : Nat) (frm to : Zone) (h : frm = .hand ∨ frm = .library) :
    looksBack (.zone a b frm to) = false := by
  rcases h with rfl | rfl <;> simp [looksBack, publicZ]

/-- 603.10a: the exile/stack/command zones look forward unless the object goes to a hand or library -/
theorem public_forward (a b : Nat) (frm to : Zone) (hf : frm ≠ .battlefield ∧ frm ≠ .graveyard)
    (ht : to ≠ .hand ∧ to ≠ .library) : looksBack (.zone a b frm to) = false := by
  cases frm <;> cases to <;> simp_all [looksBack, publicZ]

/-- 603.10: only the listed kinds look back. Every other non-zone event looks forward (R24: phasing
out, unattaching, losing control, countering, losing the game and planeswalking away are listed,
603.10b-g, see LookBackAll) -/
theorem nonzone_forward (e : Event) (h : ∀ a b f t, e ≠ .zone a b f t)
    (h2 : ∀ o, e ≠ .phasedOut o) (h3 : ∀ o t, e ≠ .unattached o t) (h4 : ∀ o p, e ≠ .ctlLost o p)
    (h5 : ∀ s, e ≠ .countered s) (h6 : ∀ p, e ≠ .lost p) (h7 : ∀ p, e ≠ .planeswalkAway p) : looksBack e = false := by
  cases e with
  | zone a b f t => exact (h a b f t rfl).elim
  | phasedOut o => exact (h2 o rfl).elim
  | unattached o t => exact (h3 o t rfl).elim
  | ctlLost o p => exact (h4 o p rfl).elim
  | countered s => exact (h5 s rfl).elim
  | lost p => exact (h6 p rfl).elim
  | planeswalkAway p => exact (h7 p rfl).elim
  | _ => rfl

/-- A forward event cannot also be a graveyard departure. -/
theorem no_graveyard_entrant_of_forward (e : Event) (h : looksBack e = false) :
    graveyardEntrant e = none := by
  cases e with
  | zone a b frm to => cases frm <;> cases to <;> simp_all [looksBack, graveyardEntrant]
  | _ => rfl

/-- A look-back event with only one observation reads the old game. -/
theorem fires_back (abil : GO → List GPat) (pre post : Game) (e : Event) (h : looksBack e = true)
    (noEntry : graveyardEntrant e = none) :
    fires abil pre post e = fires abil pre pre e := by
  simp [fires, lookIn, h, graveyardEntryFires, noEntry]

/-- The trigger check for a forward event reads the new game. -/
theorem fires_fwd (abil : GO → List GPat) (pre post : Game) (e : Event) (h : looksBack e = false) :
    fires abil pre post e = fires abil post post e := by
  simp [fires, lookIn, h, graveyardEntryFires, no_graveyard_entrant_of_forward e h]

/-- 603.10a: an ability keyed to a graveyard departure uses the
earlier board. A fresh battlefield entrant can contribute its own
additional triggers. -/
theorem gy_leave_reads_pre (abil : GO → List GPat) (pre post : Game) (a b : Nat) (to : Zone) :
    fires abil pre pre (.zone a b .graveyard to) ⊆ fires abil pre post (.zone a b .graveyard to) := by
  intro w hw
  simp only [fires, lookIn, leave_gy, if_true, graveyardEntryFires_same, List.append_nil] at hw ⊢
  rcases List.mem_append.mp hw with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

end CR.LookBack

/-!
# CR 502 / 703.4a-c — untap step turn-based actions, and 500.5 mana emptying

* 502.1 phasing: AP's phased-in permanents with phasing phase out, AP's phased-out ones phase in
* 502.3 AP untaps all permanents they control, except those an effect keeps tapped
        ("doesn't untap"), simultaneously
* 500.5 / 703.4q unspent mana empties as each step and phase ends
-/
namespace CR.Un

structure P where
  ctrl : Nat
  tapped : Bool
  phasing : Bool      -- has phasing
  phasedOut : Bool
  stays : Bool        -- an effect says it doesn't untap during untap step
deriving DecidableEq, Repr

/-- 502.1 (phased-out permanents are treated as though they don't exist, so they don't untap). -/
def phase (ap : Nat) (p : P) : P :=
  if p.ctrl = ap then
    if p.phasedOut then { p with phasedOut := false }
    else if p.phasing then { p with phasedOut := true } else p
  else p

/-- 502.3 -/
def untap (ap : Nat) (p : P) : P :=
  if p.ctrl = ap && !p.phasedOut && !p.stays then { p with tapped := false } else p

def untapStep (ap : Nat) (ps : List P) : List P := ps.map (untap ap ∘ phase ap)

theorem untapped (ap : Nat) (ps : List P) :
    ∀ q ∈ untapStep ap ps, q.ctrl = ap → q.phasedOut = false → q.stays = false → q.tapped = false := by
  intro q hq hc ho hs
  simp only [untapStep, List.mem_map, Function.comp] at hq
  obtain ⟨p, _, rfl⟩ := hq
  generalize phase ap p = r at *
  unfold untap at *
  by_cases h : (r.ctrl = ap && !r.phasedOut && !r.stays) = true
  · rw [if_pos h]
  · rw [if_neg h] at ho hs hc ⊢; simp_all

/-- other players' permanents are untouched by the active player's untap step. -/
theorem others_same (ap : Nat) (p : P) (h : p.ctrl ≠ ap) : (untap ap ∘ phase ap) p = p := by
  simp [Function.comp, phase, untap, h]

/-- "doesn't untap" is respected: a tapped permanent with `stays` remains tapped. -/
theorem stays_tapped (ap : Nat) (p : P) (h : p.stays = true) (ht : p.tapped = true) :
    ((untap ap ∘ phase ap) p).tapped = true := by
  simp only [Function.comp, untap, phase]
  split <;> split <;> (try split) <;> simp_all

/-- 502.1: phasing alternates — a permanent with phasing phases out on one of its
controller's untap steps and back in on the next. -/
theorem phase_twice (ap : Nat) (p : P) (hc : p.ctrl = ap) (hph : p.phasing = true) :
    phase ap (phase ap p) = p := by
  cases p; simp_all [phase]; split <;> simp_all

/-- 500.5: mana pools empty between steps (pool as per-player list). -/
def emptyPools (pools : List Nat) : List Nat := pools.map fun _ => 0
theorem pools_empty (pools : List Nat) : ∀ m ∈ emptyPools pools, m = 0 := by simp [emptyPools]

end CR.Un

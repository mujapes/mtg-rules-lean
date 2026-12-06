import CR.Shields
/-!
# Shield lifetimes (611.2 / 514.2): where prevention shields live and when they end
* "this turn" shields (most 615.7/615.8 spells) end in the cleanup step, 514.2
* static shields (615.10 from a permanent's ability) last while the source is on the battlefield (611.3)
* a used next-instance shield or an amount shield at 0 does nothing more and may be dropped
Store: per recipient id (player or object), a list of (duration, shield), in creation order;
616.1 order is chosen at use time, so storage order carries no rule meaning.
-/
namespace CR.ShieldLife
open CR.Prev

inductive Dur where
  | eot
  | whileOn (src : Nat)
deriving DecidableEq

abbrev Store := List (Nat × Dur × Sh)

/-- 514.2 cleanup: "until end of turn" / "this turn" shields end -/
def cleanup (s : Store) : Store := s.filter (fun e => e.2.1 != .eot)

/-- 611.3: a static ability's shield exists only while its source is on the battlefield -/
def alive (onBf : Nat → Bool) (s : Store) : Store :=
  s.filter (fun e => match e.2.1 with | .whileOn src => onBf src | .eot => true)

def spent : Sh → Bool
  | .amount n => n == 0
  | .nextInst u => u
  | .static _ => false

/-- dropping spent shields changes no later prevention -/
theorem spent_inert (s : Sh) (h : spent s = true) (u : Bool) (d : Nat) : (apply u d s).1 = d := by
  cases s <;> simp_all [spent, apply]

theorem cleanup_no_eot (s : Store) : ∀ e ∈ cleanup s, e.2.1 ≠ .eot := by
  intro e he; simp [cleanup, List.mem_filter] at he; exact he.2

theorem cleanup_keeps_static (s : Store) (e) (h : e ∈ s) (hs : e.2.1 ≠ .eot) : e ∈ cleanup s := by
  simp [cleanup, List.mem_filter]; exact ⟨h, hs⟩

/-- a source leaving takes its shields with it -/
theorem alive_gone (onBf : Nat → Bool) (s : Store) (e) (h : e ∈ alive onBf s) (src) (hd : e.2.1 = .whileOn src) :
    onBf src = true := by
  simp [alive, List.mem_filter] at h; rw [hd] at h; exact h.2
end CR.ShieldLife

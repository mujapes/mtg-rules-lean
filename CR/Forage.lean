import CR.Evidence
/-!
# 701.61 forage / 701.63 endure (either-or actions)
* forage: exile three cards from your graveyard OR sacrifice a Food; can only choose a doable
  option (as a cost, 118.3: can't pay unless one is possible)
* endure N: N counters on it, or (if not) create an N/N Spirit token; endure 0 does nothing
-/
namespace CR.Forage

inductive Fo where | exile3 (cards : List Nat) | sacFood (f : Nat)

def forageOK (gy foods : List Nat) : Fo → Bool
  | .exile3 cs => cs.length == 3 && cs.all gy.contains && cs.Nodup
  | .sacFood f => foods.contains f

theorem forage_impossible (gy foods : List Nat) (o : Fo) (hg : gy.length < 3) (hf : foods = []) (hd : gy.Nodup) :
    forageOK gy foods o = false := by
  cases o with
  | sacFood f => simp [forageOK, hf]
  | exile3 cs =>
    have tl : ∀ l : List Nat, CR.Evid.total (fun _ => 1) l = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp only [CR.Evid.total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
    cases h : forageOK gy foods (.exile3 cs) with
    | false => rfl
    | true =>
      simp only [forageOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
      have hs : cs ⊆ gy := fun x hx => by simpa using h.1.2 x hx
      have := CR.Evid.total_le (fun _ => 1) gy cs h.2 hs hd
      rw [tl, tl] at this; omega

inductive En where | counters | token

/-- (counters added, token size or none) -/
def endure (n : Nat) : En → Nat × Option Nat
  | .counters => if n = 0 then (0, none) else (n, none)
  | .token => if n = 0 then (0, none) else (0, some n)

theorem endure_zero (c : En) : endure 0 c = (0, none) := by cases c <;> rfl
end CR.Forage

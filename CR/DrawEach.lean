import CR.DrawGame
/-!
# 121.2c several players draw: active player first, then each other player in turn order

`drawEach seats n g`: each seat in the list (APNAP order, 101.4) performs n draws, one player
after the other (121.2c). Proven on the real Game: one player's draws never touch another
player's library, so every player ends with exactly what their own draws leave; the order only
decides the order of the events.
-/
namespace CR.DrawEach
open CR CR.Gm CR.DrawG

theorem drawL_other (ap q f : Nat) (hq : q ≠ ap) : ∀ (l : List GO) r, drawL ap f l = some r →
    (r.1.filter (isLib q)).length = (l.filter (isLib q)).length
  | [], _, h => by simp [drawL] at h
  | o :: os, r, h => by
    unfold drawL at h
    split at h
    · rename_i hl
      cases h
      have h1 : isLib q o = false := by
        simp only [isLib, Bool.and_eq_true, beq_iff_eq] at hl
        simp [isLib, hl.2, Ne.symm hq]
      simp only [List.filter_cons, h1, Bool.false_eq_true, ite_false]; simp [isLib]
    · cases hd : drawL ap f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        have := drawL_other ap q f hq os r' hd
        simp only [List.filter_cons]; split <;> simp [this]

/-- a draw by ap leaves every other player's library count unchanged -/
theorem draw_other_lib (ap q : Nat) (g : Game) (hq : q ≠ ap) : libCount (drawG ap g) q = libCount g q := by
  unfold drawG libCount
  cases hd : drawL ap g.fresh g.objs with
  | none => rfl
  | some r => exact drawL_other ap q g.fresh hq g.objs r hd

theorem draws_other_lib (ap q : Nat) (hq : q ≠ ap) : ∀ (n : Nat) (g : Game),
    libCount (drawsG ap n g) q = libCount g q
  | 0, _ => rfl
  | n + 1, g => by
    simp only [drawsG]; rw [draws_other_lib ap q hq n, draw_other_lib ap q g hq]

theorem draws_pls_length (ap : Nat) : ∀ (n : Nat) (g : Game), (drawsG ap n g).pls.length = g.pls.length
  | 0, _ => rfl
  | n + 1, g => by simp only [drawsG]; rw [draws_pls_length ap n, draw_pls_length]

/-- 121.2c: each seat in APNAP order draws n, one player after another -/
def drawEach (n : Nat) : List Nat → Game → Game
  | [], g => g
  | s :: ss, g => drawEach n ss (drawsG s n g)

/-- 121.2c: whatever the order, every listed player (each listed once) ends with their library
reduced by n (down to 0), and unlisted players are untouched -/
theorem drawEach_lib (n : Nat) : ∀ (seats : List Nat) (g : Game) (q : Nat), seats.Nodup →
    (∀ s ∈ seats, s < g.pls.length) →
    libCount (drawEach n seats g) q = if q ∈ seats then libCount g q - n else libCount g q
  | [], g, q, _, _ => by simp [drawEach]
  | s :: ss, g, q, hnd, hl => by
    simp only [drawEach]
    have hnd' := (List.nodup_cons.mp hnd)
    have hl' : ∀ x ∈ ss, x < (drawsG s n g).pls.length := by
      intro x hx; rw [draws_pls_length]; exact hl x (List.mem_cons_of_mem s hx)
    rw [drawEach_lib n ss (drawsG s n g) q hnd'.2 hl']
    by_cases hq : q = s
    · subst hq
      have h1 := (draws q n g (hl q (List.mem_cons_self ..))).1
      simp [hnd'.1, h1]
    · rw [draws_other_lib s q hq n g]
      simp [hq]

end CR.DrawEach

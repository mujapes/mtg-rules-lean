/-! Excess damage (HOLES #29): 120.4a (damage assignment/redirect) counts deathtouch
(lethal = 1) and already-marked damage; 120.10 (excess-damage triggers) uses
toughness minus marked damage and omits deathtouch.
Proved: (1) same creature, same damage, two different excess values;
(2) perfected single definition = 120.4a's lethal, used by both; it agrees with
120.10 whenever the source lacks deathtouch. -/

def lethal (t m : Nat) (dt : Bool) : Nat :=
  if dt then (if m > 0 then 0 else 1) else t - m

def excess4a (t m d : Nat) (dt : Bool) : Nat := d - lethal t m dt
def excess10 (t m d : Nat) : Nat := d - (t - m)

theorem differ : excess4a 3 0 3 true ≠ excess10 3 0 3 := by decide

theorem agree_no_dt (t m d : Nat) : excess4a t m d false = excess10 t m d := by
  simp [excess4a, excess10, lethal]

import CR.Range
/-!
# 506.2 / 508.1b / 802 what each attacking creature attacks (multiplayer, range of influence)

* 508.1b each attacking creature attacks exactly one player, planeswalker or battle
* 802.3  in multiplayer the attacking player chooses a defending player / planeswalker / battle
         for EACH attacker separately; 506.2 the defending players are those attacked
* 801.3  only opponents within the attacking player's range of influence can be attacked
* 506.2/310.8 a battle can be attacked only if it's protected by an opponent (Siege)
`what` = targets with their controller/protector seat; `opp` = opponent relation.
-/
namespace CR

inductive ATgt where
  | pl (p : Nat) | pw (id : Nat) | battle (id : Nat)
deriving DecidableEq, Repr

/-- the player behind a target: the player, the planeswalker's controller, the battle's protector -/
def ATgt.who (ctl : Nat → Nat) : ATgt → Nat
  | .pl p => p | .pw i => ctl i | .battle i => ctl i

def legalTgt (ring : List Nat) (r : Nat) (ap : Nat) (opp : Nat → Nat → Bool) (ctl : Nat → Nat) (t : ATgt) : Bool :=
  opp ap (t.who ctl) && inRange ring r ap (t.who ctl)

/-- 508.1b: a declaration lists each attacker once, each with one legal target -/
def legalDecl (ring : List Nat) (r ap : Nat) (opp : Nat → Nat → Bool) (ctl : Nat → Nat) (d : List (Nat × ATgt)) : Bool :=
  (d.map (·.1)).Nodup && d.all fun a => legalTgt ring r ap opp ctl a.2

/-- 506.2: the defending players = everyone attacked -/
def defenders (ctl : Nat → Nat) (d : List (Nat × ATgt)) : List Nat := (d.map fun a => a.2.who ctl).eraseDups

theorem one_target_each (ring : List Nat) (r ap : Nat) (opp : Nat → Nat → Bool) (ctl : Nat → Nat) (d : List (Nat × ATgt)) (h : legalDecl ring r ap opp ctl d = true)
    (a : Nat) (t t' : ATgt) (h1 : (a, t) ∈ d) (h2 : (a, t') ∈ d) : t = t' := by
  simp only [legalDecl, Bool.and_eq_true, decide_eq_true_eq] at h
  exact key d h.1 h1 h2
where
  key : ∀ (d : List (Nat × ATgt)), (d.map (·.1)).Nodup → ∀ {a t t'}, (a, t) ∈ d → (a, t') ∈ d → t = t'
  | [], _, _, _, _, h1, _ => by cases h1
  | x :: xs, hn, a, t, t', h1, h2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
    · rw [← e1] at e2; cases e2; rfl
    · exact absurd ⟨_, e2, by rw [← e1]⟩ hn.1
    · exact absurd ⟨_, e1, by rw [← e2]⟩ hn.1
    · exact key xs hn.2 e1 e2

/-- you never attack yourself or a teammate (non-opponent) -/
theorem only_opponents (ring : List Nat) (r ap : Nat) (opp : Nat → Nat → Bool) (ctl : Nat → Nat) (d : List (Nat × ATgt)) (h : legalDecl ring r ap opp ctl d = true)
    (a : Nat) (t : ATgt) (ht : (a, t) ∈ d) : opp ap (t.who ctl) = true := by
  simp only [legalDecl, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ ht; simp only [legalTgt, Bool.and_eq_true] at this; exact this.1

/-- 801.3: every attacked player is within range -/
theorem attacked_in_range (ring : List Nat) (r ap : Nat) (opp : Nat → Nat → Bool) (ctl : Nat → Nat) (d : List (Nat × ATgt)) (h : legalDecl ring r ap opp ctl d = true)
    (p : Nat) (hp : p ∈ defenders ctl d) : inRange ring r ap p = true := by
  simp only [defenders, List.mem_eraseDups, List.mem_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  simp only [legalDecl, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ ha; simp only [legalTgt, Bool.and_eq_true] at this; exact this.2

/-- 506.2: every defending player is an opponent of the attacking player -/
theorem defenders_opp (ring : List Nat) (r ap : Nat) (opp : Nat → Nat → Bool) (ctl : Nat → Nat) (d : List (Nat × ATgt)) (h : legalDecl ring r ap opp ctl d = true)
    (p : Nat) (hp : p ∈ defenders ctl d) : opp ap p = true := by
  simp only [defenders, List.mem_eraseDups, List.mem_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  exact only_opponents ring r ap opp ctl d h a.1 a.2 ha

end CR

namespace CR
/-- 510.1b: an unblocked attacker assigns its damage to the player/planeswalker/battle it attacks -/
def tgtOf (d : List (Nat × ATgt)) (a : Nat) : Option ATgt := (d.find? (·.1 == a)).map (·.2)

theorem tgtOf_declared (ring : List Nat) (r ap : Nat) (opp : Nat → Nat → Bool) (ctl : Nat → Nat) (d : List (Nat × ATgt))
    (h : legalDecl ring r ap opp ctl d = true) (a : Nat) (t : ATgt) (ht : (a, t) ∈ d) : tgtOf d a = some t := by
  unfold tgtOf
  cases hf : d.find? (·.1 == a) with
  | none => have := List.find?_eq_none.mp hf _ ht; simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have ha := List.find?_some hf; simp at ha
    obtain ⟨b, u⟩ := x; simp at ha; subst ha
    simp [one_target_each ring r ap opp ctl d h b u t hx ht]
end CR

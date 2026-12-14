import CR.ReplGame
import CR.LayerType
/-!
# GAP 91 (700.8b): party size = maximum matching of creatures to the 4 roles
(Cleric, Rogue, Warrior, Wizard), each creature filling at most one role. Greedy is wrong
(a Cleric-Rogue taking Cleric can block a Cleric-only creature). Engine: brute force over roles.
-/
namespace CR.PartyMatch
open CR CR.Gm CR.GameValid

abbrev Creature := List Nat   -- roles 0..3 it can fill

/-- best party using roles `rs`, creatures `cs`: try every creature for the first role, or skip it -/
def best : List Nat → List Creature → Nat
  | [], _ => 0
  | r :: rs, cs =>
    let skip := best rs cs
    let tries := (List.range cs.length).map (fun i =>
      if (cs.getD i []).contains r then 1 + best rs (cs.eraseIdx i) else 0)
    tries.foldl max skip

def party (cs : List Creature) : Nat := best [0, 1, 2, 3] cs

/-- A party assignment may leave a role empty. Assigning a creature
removes it from the candidates for every following role. -/
inductive Assignment : List Nat → List Creature → Nat → Prop where
  | empty (cs) : Assignment [] cs 0
  | skip (role) : Assignment roles cs n → Assignment (role :: roles) cs n
  | take (index) : (cs.getD index []).contains role = true →
      Assignment roles (cs.eraseIdx index) n → Assignment (role :: roles) cs (n + 1)

private theorem foldMax_spec (xs : List Nat) (base : Nat) :
    base ≤ xs.foldl max base ∧
    (∀ score ∈ xs, score ≤ xs.foldl max base) ∧
    xs.foldl max base ∈ base :: xs := by
  induction xs generalizing base with
  | nil => simp
  | cons next rest ih =>
    have h := ih (max base next)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, ?_, ?_⟩
    · intro score member
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_trans (Nat.le_max_right _ _) h.1
      · exact h.2.1 score later
    · rcases List.mem_cons.mp h.2.2 with equal | later
      · rcases Nat.le_total base next with up | down
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (equal.trans (Nat.max_eq_right up)))))
        · exact List.mem_cons.mpr (Or.inl (equal.trans (Nat.max_eq_left down)))
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr later)))

theorem assignment_le_best (fit : Assignment roles cs n) : n ≤ best roles cs := by
  induction fit with
  | empty => simp [best]
  | skip role _ ih =>
    exact Nat.le_trans ih (foldMax_spec _ _).1
  | @take roles n role cs index eligible _ ih =>
    have bounded : index < cs.length := by
      by_cases h : index < cs.length
      · exact h
      · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt h)] at eligible
    have candidate : 1 + best roles (cs.eraseIdx index) ∈
        (List.range cs.length).map (fun i => if (cs.getD i []).contains role
          then 1 + best roles (cs.eraseIdx i) else 0) :=
      List.mem_map.mpr ⟨index, List.mem_range.mpr bounded, by simp only [eligible, ite_true]⟩
    exact Nat.le_trans (by omega) ((foldMax_spec _ _).2.1 _ candidate)

theorem best_is_assignment (roles : List Nat) (cs : List Creature) : Assignment roles cs (best roles cs) := by
  induction roles generalizing cs with
  | nil => exact .empty cs
  | cons role rest ih =>
    let scores := (List.range cs.length).map (fun i => if (cs.getD i []).contains role
      then 1 + best rest (cs.eraseIdx i) else 0)
    change Assignment (role :: rest) cs (scores.foldl max (best rest cs))
    have h := foldMax_spec scores (best rest cs)
    rcases List.mem_cons.mp h.2.2 with equal | member
    · rw [equal]
      exact .skip role (ih cs)
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp member
      split at hi
      · rename_i good
        rw [← hi, Nat.add_comm]
        exact .take i good (ih _)
      · have equal : scores.foldl max (best rest cs) = best rest cs := by omega
        rw [equal]
        exact .skip role (ih cs)

theorem assignment_bound (fit : Assignment roles cs n) : n ≤ roles.length := by
  induction fit <;> simp_all <;> omega

/-- The subtype IDs follow the engine's subtype table. Rogue is also an outlaw. -/
def roleSubtypes : List Nat := [9017, 9014, 9018, 9019]

/-- The creatures and roles are evaluated on the live battlefield,
including changes to control and creature types. -/
def partyCandidates (g : Game) (player : Nat) : List (Nat × Creature) :=
  (g.objs.filter (fun o => onBf o && !(g.out.any (·.1 == o.p.id)))).filterMap fun o =>
    let now := UNow.uNow g.tbase g o o.p.id
    if now.ctrl == player && now.ty.cre then
      some (o.p.id, (List.range 4).filter fun role =>
        roleSubtypes[role]?.any now.ty.subs.contains)
    else none

def partySize (g : Game) (player : Nat) : Nat := party ((partyCandidates g player).map Prod.snd)

def hasFullParty (g : Game) (player : Nat) : Bool := partySize g player == 4

/-- An effect that refers to the size of a party reads it at resolution. -/
def withPartySize (player : Nat) (effect : Nat → EffI) : EffI :=
  .look (fun g => partySize g player) effect

theorem withPartySize_run (g : Game) (player : Nat) (effect : Nat → EffI) :
    (withPartySize player effect).run g = (effect (partySize g player)).run g := rfl

theorem partySize_bound (g : Game) (player : Nat) : partySize g player ≤ 4 :=
  assignment_bound (best_is_assignment [0, 1, 2, 3] _)

theorem partySize_maximal (g : Game) (player n : Nat)
    (fit : Assignment [0, 1, 2, 3] ((partyCandidates g player).map Prod.snd) n) :
    n ≤ partySize g player :=
  assignment_le_best fit

theorem fullParty_iff (g : Game) (player : Nat) : hasFullParty g player = true ↔
    partySize g player = 4 := by simp [hasFullParty]

/-- 700.8d: a deliberate choice names one creature or leaves a role vacant.
A creature already chosen for another role is no longer a candidate. -/
def chooseMembers (pick : Nat → Option Nat) :
    List Nat → List (Nat × Creature) → List (Nat × Nat)
  | [], _ => []
  | role :: roles, cs =>
    match pick role with
    | none => chooseMembers pick roles cs
    | some id =>
      if cs.any (fun c => c.1 == id && c.2.contains role) then
        (role, id) :: chooseMembers pick roles (cs.filter (·.1 != id))
      else chooseMembers pick roles cs

theorem chosen_member (pick : Nat → Option Nat) (roles : List Nat) (cs : List (Nat × Creature))
    (role id : Nat) (inParty : (role, id) ∈ chooseMembers pick roles cs) :
    role ∈ roles ∧ pick role = some id ∧ ∃ c ∈ cs, c.1 = id ∧ role ∈ c.2 := by
  induction roles generalizing cs with
  | nil => simp [chooseMembers] at inParty
  | cons r rs ih =>
    simp only [chooseMembers] at inParty
    split at inParty
    · obtain ⟨hr, hp, c, hc, rest⟩ := ih _ inParty
      exact ⟨List.mem_cons_of_mem _ hr, hp, c, hc, rest⟩
    · rename_i selected choice
      split at inParty
      · rename_i compatible
        rcases List.mem_cons.mp inParty with head | tail
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj head
          obtain ⟨c, hc, hit⟩ := List.any_eq_true.mp compatible
          exact ⟨List.mem_cons_self .., choice, c, hc, by simpa using hit⟩
        · obtain ⟨hr, hp, c, hc, rest⟩ := ih _ tail
          exact ⟨List.mem_cons_of_mem _ hr, hp, c, (List.mem_filter.mp hc).1, rest⟩
      · obtain ⟨hr, hp, c, hc, rest⟩ := ih _ inParty
        exact ⟨List.mem_cons_of_mem _ hr, hp, c, hc, rest⟩

theorem chosen_distinct (pick : Nat → Option Nat) (roles : List Nat) (cs : List (Nat × Creature)) :
    ((chooseMembers pick roles cs).map Prod.snd).Nodup := by
  induction roles generalizing cs with
  | nil => simp [chooseMembers]
  | cons role roles ih =>
    unfold chooseMembers
    split
    · exact ih _
    · rename_i id _
      split
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih _⟩
        intro found
        obtain ⟨⟨r, member⟩, inParty, same⟩ := List.mem_map.mp found
        obtain ⟨_, _, c, hc, equal, _⟩ := chosen_member _ _ _ _ _ inParty
        have different : c.1 ≠ id := by simpa using (List.mem_filter.mp hc).2
        exact different (equal.trans same)
      · exact ih _

theorem chosen_roles_distinct (pick : Nat → Option Nat) (roles : List Nat) (cs : List (Nat × Creature))
    (unique : roles.Nodup) : ((chooseMembers pick roles cs).map Prod.fst).Nodup := by
  induction roles generalizing cs with
  | nil => simp [chooseMembers]
  | cons role roles ih =>
    obtain ⟨newRole, rest⟩ := List.nodup_cons.mp unique
    unfold chooseMembers
    split
    · exact ih _ rest
    · split
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih _ rest⟩
        intro found
        obtain ⟨⟨r, id⟩, inParty, equal⟩ := List.mem_map.mp found
        exact newRole (equal ▸ (chosen_member _ _ _ _ _ inParty).1)
      · exact ih _ rest

/-- The ordinary player choice input uses 0 to leave a role vacant and
one more than the object's ID to choose a creature. -/
def chosenParty (g : Game) (player key : Nat) : List (Nat × Nat) :=
  chooseMembers (fun role => match g.picks (player, key + role) with
    | 0 => none
    | id + 1 => some id) [0, 1, 2, 3] (partyCandidates g player)

def withChosenParty (player key : Nat) (effect : List Nat → EffI) : EffI :=
  ReplGame.lookL (fun g => (chosenParty g player key).map Prod.snd) effect

theorem withChosenParty_run (g : Game) (player key : Nat) (effect : List Nat → EffI) :
    (withChosenParty player key effect).run g =
      (effect ((chosenParty g player key).map Prod.snd)).run g :=
  ReplGame.lookL_run _ _ _

/-- greedy trap: [Cleric+Rogue], [Cleric] -> 2, not 1 -/
theorem greedy_trap : party [[0, 1], [0]] = 2 := by decide
/-- a changeling alone fills one role -/
theorem one_changeling : party [[0, 1, 2, 3]] = 1 := by decide
theorem full_party : party [[0], [1], [2], [3], [0]] = 4 := by decide

end CR.PartyMatch

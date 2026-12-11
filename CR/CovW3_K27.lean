import CR.KwTrigGen
/-!
# W3 K27: committing a crime (700.13) as a game-inherent trigger condition

The loop logs one becomes-the-target event per chosen target when a spell is cast, an ability is
activated or a triggered ability is put on the stack (115.10: Event.target / Event.targetPl with the
entry (source, index) and its controller). A player commits a crime when such an entry of theirs targets
an opponent, a permanent or spell an opponent controls, or a card in an opponent's graveyard; the
crime row of the game-inherent table (Game.gT) triggers ONCE per such entry: on the first of its target
events that is criminal (the entry's target events are logged together).
-/
namespace CR.CovW3_K27
open CR CR.Gm CR.KwTrigGen

/-- the target event names an opponent of its controller c, or an object an opponent controls on the
battlefield or the stack, or a card in an opponent's graveyard -/
def crimeEv (v : GV) : Event → Bool
  | .targetPl _ p c _ => p != c
  | .target _ t c _ => v.objs.any fun o => o.p.id == t &&
      (((o.zone == .battlefield || o.zone == .stack) && o.p.ctrl != c) || (o.zone == .graveyard && o.owner != c))
  | _ => false

/-- the entry (source, index) and controller of a target event -/
def entryOf : Event → Option (Nat × Nat × Nat)
  | .targetPl s _ c ix => some (s, ix, c)
  | .target s _ c ix => some (s, ix, c)
  | _ => none

def sameEntry (e e' : Event) : Bool := (entryOf e).isSome && entryOf e == entryOf e'

/-- 700.13: "whenever [a player] commits a crime": once per criminal entry, controlled by and referring to that player -/
def crimeRow : GV → Event → List (Nat × Nat) := fun v e =>
  match entryOf e with
  | some (_, _, c) => if crimeEv v e && v.evs.find? (fun e' => sameEntry e e' && crimeEv v e') == some e then [(c, c)] else []
  | none => []

/-- THEOREM (700.13): the crime row triggers on a target event exactly when it is criminal and the first
criminal target event of its entry in the log, for the entry's controller -/
theorem crime_iff (v : GV) (e : Event) (cx : Nat × Nat) :
    cx ∈ crimeRow v e ↔ ∃ s ix c, entryOf e = some (s, ix, c) ∧ crimeEv v e = true ∧
      v.evs.find? (fun e' => sameEntry e e' && crimeEv v e') = some e ∧ cx = (c, c) := by
  unfold crimeRow
  cases h : entryOf e with
  | none => simp
  | some sic =>
    obtain ⟨s, ix, c⟩ := sic
    simp only
    constructor
    · intro hm; split at hm
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp at hm; exact ⟨s, ix, c, rfl, hc.1, hc.2, hm⟩
      · cases hm
    · rintro ⟨s', ix', c', he, hc, hf, rfl⟩
      simp at he; obtain ⟨rfl, rfl, rfl⟩ := he
      simp [hc, hf]

/-- THEOREM (700.13): one crime per entry: two target events of the same entry that both make the row
trigger are the same event (the first criminal one) -/
theorem crime_once (v : GV) (e1 e2 : Event) (c1 c2 : Nat × Nat) (h1 : c1 ∈ crimeRow v e1) (h2 : c2 ∈ crimeRow v e2)
    (hs : sameEntry e1 e2 = true) : e1 = e2 := by
  obtain ⟨s, ix, c, he1, _, hf1, _⟩ := (crime_iff v e1 c1).mp h1
  obtain ⟨s', ix', c', he2, _, hf2, _⟩ := (crime_iff v e2 c2).mp h2
  have heq : (fun e' => sameEntry e1 e' && crimeEv v e') = (fun e' => sameEntry e2 e' && crimeEv v e') := by
    funext e'
    have : entryOf e1 = entryOf e2 := by simp [sameEntry] at hs; exact hs.2
    simp [sameEntry, this]
  rw [heq, hf2] at hf1
  exact (Option.some.inj hf1).symm

/-- THEOREM (700.13, 603.2): with the crime row in the inherent table, the trigger is collected
(controller: the criminal) -/
theorem crime_fires (g : Game) (j : Nat) (ht : g.gT[j]? = some crimeRow) (e : Event) (c : Nat) (h : (c, c) ∈ crimeRow g.view e) :
    (⟨c, (c, gtKey j c c)⟩ : Waiting (Nat × Nat)) ∈ gtFires g e :=
  (gt_fires_iff g e _).mpr ⟨j, crimeRow, ht, (c, c), h, rfl⟩

end CR.CovW3_K27

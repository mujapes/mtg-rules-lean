import CR.GameValidP3
import CR.ReplGame
/-!
# W3 K01/K25/K06: choices by several players in APNAP order inside an effect (101.4, 101.4b/c/e,
# 701.38a/d votes, 608.2e)

On the machine a resolving effect reads each player's choice from the game's choice input
(Game.picks, 608.2d) as it resolves (EffI.look). `chooseAll ord k n feas prev act` asks the players of
`ord` one after another; the choice key of each player encodes the choices already made (hkey), so a
player's choice may depend on what the earlier players chose (101.4b); after the last choice the
action `act` runs ONCE on all choices together (the actions happen simultaneously, 101.4). APNAP
order = turn order starting with the active player (apOrder).
-/
namespace CR.CovW3_K01
open CR CR.Gm CR.GameValid

/-- 101.4: the active player first, then the others in turn order -/
def apOrder (n ap : Nat) : List Nat := (List.range n).map (fun d => (ap + d) % n)

/-- the choice key of a player given the choices made before (101.4b) -/
def hkey (k : Nat) (prev : List Nat) : Nat := prev.foldl (fun h c => h * 1024 + c + 1) k

def chooseAll (k n : Nat) (feas : Game → Nat → Nat → Bool) (act : List (Nat × Nat) → EffI) :
    List Nat → List (Nat × Nat) → EffI
  | [], prev => act prev
  | pl :: rest, prev => .look (fun g => pickC g pl (hkey k (prev.map (·.2))) false 0 n (fun g' => feas g' pl))
      (fun c => chooseAll k n feas act rest (prev ++ [(pl, c)]))

/-- THEOREM (101.4, 608.2e): the players choose one after another in the given order (each choice
read on the game as it is, no action in between), and then the action happens once on all the
choices: the result is the action on the list of (player, choice) whose players are exactly the order -/
theorem chooseAll_run (k n : Nat) (feas : Game → Nat → Nat → Bool) (act : List (Nat × Nat) → EffI) (g : Game) :
    ∀ (ord : List Nat) (prev : List (Nat × Nat)), ∃ cs : List (Nat × Nat),
      (chooseAll k n feas act ord prev).run g = (act (prev ++ cs)).run g ∧ cs.map (·.1) = ord
  | [], prev => ⟨[], by simp [chooseAll], rfl⟩
  | pl :: rest, prev => by
    obtain ⟨cs, h1, h2⟩ := chooseAll_run k n feas act g rest
      (prev ++ [(pl, pickC g pl (hkey k (prev.map (·.2))) false 0 n (fun g' => feas g' pl))])
    refine ⟨(pl, pickC g pl (hkey k (prev.map (·.2))) false 0 n (fun g' => feas g' pl)) :: cs, ?_, by simp [h2]⟩
    simp only [chooseAll, EffI.run]
    rw [h1]; simp

/-- THEOREM (101.4b): the first player's choice is their input for the choice key; each later
player's key includes every earlier choice, so their choice may depend on them (they know them) -/
theorem first_choice (k n : Nat) (feas : Game → Nat → Nat → Bool) (act : List (Nat × Nat) → EffI) (g : Game)
    (pl : Nat) (rest : List Nat) (prev : List (Nat × Nat)) :
    (chooseAll k n feas act (pl :: rest) prev).run g =
      (chooseAll k n feas act rest (prev ++ [(pl, pickC g pl (hkey k (prev.map (·.2))) false 0 n (fun g' => feas g' pl))])).run g := rfl

theorem hkey_cons (k : Nat) (prev : List Nat) (c : Nat) : hkey k (prev ++ [c]) = hkey k prev * 1024 + c + 1 := by
  simp [hkey, List.foldl_append]

/-- THEOREM (101.4, 101.4e): APNAP order lists every seat once, the active (or starting) player
first, then the others in turn order -/
theorem apOrder_spec (n ap : Nat) (hn : 0 < n) (ha : ap < n) :
    (apOrder n ap).length = n ∧ (apOrder n ap).head? = some ap ∧ ∀ d < n, (apOrder n ap)[d]? = some ((ap + d) % n) := by
  refine ⟨by simp [apOrder], ?_, fun d hd => by simp [apOrder, hd]⟩
  cases n with
  | zero => omega
  | succ m => simp [apOrder, List.range_succ_eq_map, Nat.mod_eq_of_lt ha]

/-- 701.38a/d: a vote: each player in turn order from the specified player, a player with m votes
votes m times in a row (at the time they would vote) -/
def voteOrder (n start : Nat) (votes : Nat → Nat) : List Nat := (apOrder n start).flatMap fun pl => List.replicate (votes pl) pl

/-- THEOREM (701.38a, 701.38d, 101.4c): voting = choosing in that order: the action sees one vote per
(player, vote) in turn order from the starting player, a player's several votes together -/
theorem vote_run (k n : Nat) (feas : Game → Nat → Nat → Bool) (act : List (Nat × Nat) → EffI) (g : Game)
    (np start : Nat) (votes : Nat → Nat) :
    ∃ cs : List (Nat × Nat), (chooseAll k n feas act (voteOrder np start votes) []).run g = (act cs).run g ∧
      cs.map (·.1) = (apOrder np start).flatMap (fun pl => List.replicate (votes pl) pl) := by
  obtain ⟨cs, h1, h2⟩ := chooseAll_run k n feas act g (voteOrder np start votes) []
  exact ⟨cs, by simpa using h1, h2⟩

/-! ## Actual votes and their choices -/

inductive VoteOption where
  | object (id : Nat)
  | label (id : Nat)
  | value (number : Int)
  deriving DecidableEq

def voteEventTag : Nat := 121

/-- One explicit vote instruction records its completed ballot in casting
order. Other choices made by `chooseAll` never emit this event. -/
def voteEvent (key : Nat) (ballot : List (Nat × Nat)) : Event :=
  .ext voteEventTag ((key : Int) :: ballot.flatMap fun (player, option) =>
    [(player : Int), (option : Int)])

def recordVote (key : Nat) (ballot : List (Nat × Nat)) : EffI :=
  .book (fun g => { g with evs := g.evs ++ [voteEvent key ballot] })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

def decodedBallot (options : List VoteOption) (ballot : List (Nat × Nat)) :=
  ballot.filterMap fun (player, option) => options[option]?.map (player, ·)

/-- Card data supplies an ordered list of objects, labels, or numeric
choices. The continuation receives the corresponding values in voting order. -/
def vote (seats start key : Nat) (votes : Nat → Nat) (options : List VoteOption)
    (decideResult : List (Nat × VoteOption) → EffI) : EffI :=
  if options.isEmpty then decideResult [] else
    ReplGame.lookL (fun g => (voteOrder seats start votes).filter (liveP g)) fun voters =>
      chooseAll key options.length (fun _ _ _ => true) (fun ballot =>
        let handle := decideResult (decodedBallot options ballot)
        if ballot.isEmpty then handle else .seq (recordVote key ballot) handle) voters []

def optionVoteCount (ballot : List (Nat × VoteOption)) (option : VoteOption) : Nat :=
  ballot.countP (fun vote => decide (vote.2 = option))

/-- Keep every option tied for the highest count. Casting order does
not select a winner. -/
def votingLeaders (options : List VoteOption) (ballot : List (Nat × VoteOption)) : List VoteOption :=
  let highest := options.foldl (fun count option => max count (optionVoteCount ballot option)) 0
  options.eraseDups.filter (fun option => optionVoteCount ballot option == highest)

def voteTallyResult (options : List VoteOption) (ballot : List (Nat × VoteOption))
    (single : VoteOption → EffI) (other : List VoteOption → EffI) : EffI :=
  match votingLeaders options ballot with
  | [winner] => single winner
  | tied => other tied

/-- 609.5: a vote whose effect uses the highest count supplies its
own continuation for a tie. The full set of leaders reaches it. -/
def voteHighest (seats start key : Nat) (votes : Nat → Nat) (options : List VoteOption)
    (single : VoteOption → EffI) (other : List VoteOption → EffI) : EffI :=
  vote seats start key votes options (fun ballot => voteTallyResult options ballot single other)

theorem tiedVote_uses_supplied_effect (options : List VoteOption) (ballot : List (Nat × VoteOption))
    (first second : VoteOption) (rest : List VoteOption) (single : VoteOption → EffI)
    (tie : List VoteOption → EffI) (leaders : votingLeaders options ballot = first :: second :: rest) :
    voteTallyResult options ballot single tie = tie (first :: second :: rest) := by
  simp [voteTallyResult, leaders]

theorem uniqueVote_uses_winner (options : List VoteOption) (ballot : List (Nat × VoteOption))
    (winner : VoteOption) (single : VoteOption → EffI) (tie : List VoteOption → EffI)
    (leaders : votingLeaders options ballot = [winner]) :
    voteTallyResult options ballot single tie = single winner := by
  simp [voteTallyResult, leaders]

#guard
  let first := VoteOption.label 1
  let second := VoteOption.label 2
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game := { objs := [], pls := [player, player], fresh := 1, picks := fun key => key.1 }
  let outcome := voteHighest 2 0 5 (fun _ => 1) [first, second]
    (fun _ => .prims 0 []) (fun leaders => .prims 0 [.life 0 leaders.length])
  ((outcome.run g).pls[0]?).any (·.life == 22)

def isVoteEvent : Event → Bool
  | .ext tag (_ :: _ :: _) => tag == voteEventTag
  | _ => false

theorem recordVote_event (key : Nat) (ballot : List (Nat × Nat)) (g : Game) :
    ((recordVote key ballot).run g).evs = g.evs ++ [voteEvent key ballot] := rfl

theorem decode_vote_option (options : List VoteOption) (player index : Nat) (value : VoteOption)
    (entry : options[index]? = some value) :
    decodedBallot options [(player, index)] = [(player, value)] := by
  simp [decodedBallot, entry]

theorem explicit_ballot_is_vote (key player choice : Nat) (others : List (Nat × Nat)) :
    isVoteEvent (voteEvent key ((player, choice) :: others)) = true := rfl

end CR.CovW3_K01

import CR.GameEff
import CR.PlayerCtrPay
/-!
# 107.14 / 107.17a / 122.1 on the real game: player counters (Game.pctr) and paying with them

R14 (GAPS 306): `Game.pctr pl k` = how many counters of kind k player pl has (poison stays in
SB.Pl.poison, 104.3d). Paying {E} / a ticket cost = `CR.PlayerCtrPay.payC` on that player's bag;
every standalone theorem carries over through `payPC_bag`.
-/
namespace CR.Gm

/-- player counter kinds (numbering of this model; poison is not one of them) -/
def PK.energy : Nat := 0
def PK.ticket : Nat := 1
def PK.experience : Nat := 2
def PK.rad : Nat := 3

inductive PlayerCounterKind where
  | poison
  | personal (key : Nat)
  deriving DecidableEq

/-- 810.10d: other player counters remain personal, while a poison
query reads the format's individual or team pool. -/
def playerCounterCount (g : Game) (player : Nat) : PlayerCounterKind → Nat
  | .poison => poisonV g player
  | .personal key => g.pctr player key

def playerHasCounter (g : Game) (player : Nat) (kind : PlayerCounterKind) : Bool :=
  decide (0 < playerCounterCount g player kind)

def playerPoisoned (g : Game) (player : Nat) : Bool :=
  playerHasCounter g player .poison

theorem player_poisoned_shared (g : Game) (player : Nat) (pool : sharedPoison g = true) :
    playerPoisoned g player = true ↔ 0 < teamPoison g player := by
  simp [playerPoisoned, playerHasCounter, playerCounterCount, poisonV, pool]

theorem personal_counter_query (g : Game) (player key : Nat) :
    playerHasCounter g player (.personal key) = true ↔ 0 < g.pctr player key := by
  change (decide (0 < g.pctr player key) = true) ↔ 0 < g.pctr player key
  rw [decide_eq_true_eq]

private def poisonSeatsTotal (selected : Nat → Bool) : Nat → List SB.Pl → Nat
  | _, [] => 0
  | seat, player :: rest =>
    (if selected seat then player.poison else 0) + poisonSeatsTotal selected (seat + 1) rest

private def drainPoison (selected : Nat → Bool) : Nat → Nat → List SB.Pl → List SB.Pl
  | _, _, [] => []
  | seat, remaining, player :: rest =>
    if selected seat then
      { player with poison := player.poison - remaining } ::
        drainPoison selected (seat + 1) (remaining - player.poison) rest
    else
      player :: drainPoison selected (seat + 1) remaining rest

private theorem drain_poison_total (selected : Nat → Bool) (seat remaining : Nat) (players : List SB.Pl) :
    poisonSeatsTotal selected seat (drainPoison selected seat remaining players) =
      poisonSeatsTotal selected seat players - remaining := by
  induction players generalizing seat remaining with
  | nil => simp [poisonSeatsTotal, drainPoison]
  | cons player rest ih =>
    cases chosen : selected seat
    · simp [poisonSeatsTotal, drainPoison, chosen, ih]
    · simp [poisonSeatsTotal, drainPoison, chosen, ih]
      omega

private theorem drain_poison_other (selected other : Nat → Bool)
    (disjoint : ∀ seat, selected seat = true → other seat = false)
    (seat remaining : Nat) (players : List SB.Pl) :
    poisonSeatsTotal other seat (drainPoison selected seat remaining players) =
      poisonSeatsTotal other seat players := by
  induction players generalizing seat remaining with
  | nil => rfl
  | cons player rest ih =>
    cases chosen : selected seat
    · simp [poisonSeatsTotal, drainPoison, chosen, ih]
    · simp [poisonSeatsTotal, drainPoison, chosen, ih, disjoint seat chosen]

private theorem poison_seats_indexed (selected : Nat → Bool) (seat : Nat) (players : List SB.Pl) :
    poisonSeatsTotal selected seat players =
      (((List.range players.length).filter (fun offset => selected (seat + offset))).map
        (fun offset => (players[offset]?.map (·.poison)).getD 0)).sum := by
  induction players generalizing seat with
  | nil => rfl
  | cons player rest ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    cases chosen : selected seat <;>
      simp [poisonSeatsTotal, List.filter_map, List.map_map,
        Function.comp_def, Nat.succ_eq_add_one, Nat.add_right_comm, chosen, ih] <;> simp only [Nat.add_assoc]

private theorem drain_poison_preserves_sharing (selected : Nat → Bool) (seat remaining : Nat)
    (players : List SB.Pl) :
    (drainPoison selected seat remaining players).all (·.sharesPoison) = players.all (·.sharesPoison) := by
  induction players generalizing seat remaining with
  | nil => rfl
  | cons player rest ih =>
    cases chosen : selected seat <;> simp [drainPoison, chosen, ih]

private def poisonPoolSeats (g : Game) (player : Nat) : Nat → Bool :=
  if sharedPoison g then fun seat => teamOf g seat == teamOf g player
  else fun seat => seat == player

/-- 810.10b: remove counters from the player's shared pool, or from
that player alone in formats without pooled poison. -/
def losePlayerPoison (g : Game) (player amount : Nat) : Game :=
  if liveP g player then
    { g with pls := drainPoison (poisonPoolSeats g player) 0 amount g.pls }
  else g

private theorem lose_player_poison_pool (g : Game) (player amount : Nat) (live : liveP g player = true) :
    poisonSeatsTotal (poisonPoolSeats g player) 0 (losePlayerPoison g player amount).pls =
      poisonSeatsTotal (poisonPoolSeats g player) 0 g.pls - amount := by
  simpa [losePlayerPoison, live] using drain_poison_total (poisonPoolSeats g player) 0 amount g.pls

private theorem lose_player_poison_other_team (g : Game) (player opponent amount : Nat)
    (pool : sharedPoison g = true) (opposes : teamOf g player ≠ teamOf g opponent) :
    poisonSeatsTotal (poisonPoolSeats g opponent) 0 (losePlayerPoison g player amount).pls =
      poisonSeatsTotal (poisonPoolSeats g opponent) 0 g.pls := by
  unfold losePlayerPoison
  split
  · apply drain_poison_other
    intro seat affected
    have team : teamOf g seat = teamOf g player := by simpa [poisonPoolSeats, pool] using affected
    simp [poisonPoolSeats, pool, team, opposes]
  · rfl

private theorem shared_poison_seats (g : Game) (player : Nat) (pool : sharedPoison g = true) :
    poisonSeatsTotal (poisonPoolSeats g player) 0 g.pls = teamPoison g player := by
  simp [poison_seats_indexed, teamPoison, mates, poisonPoolSeats, pool]

private theorem lose_poison_sharing (g : Game) (player amount : Nat) :
    sharedPoison (losePlayerPoison g player amount) = sharedPoison g := by
  unfold losePlayerPoison
  split
  · simp [sharedPoison, shared, drain_poison_preserves_sharing]
  · rfl

private theorem lose_poison_same_pool (g : Game) (player amount other : Nat) :
    poisonPoolSeats (losePlayerPoison g player amount) other = poisonPoolSeats g other := by
  unfold losePlayerPoison
  split <;> simp [poisonPoolSeats, sharedPoison, shared, teamOf, drain_poison_preserves_sharing]

theorem shared_poison_removed (g : Game) (player amount : Nat)
    (live : liveP g player = true) (pool : sharedPoison g = true) :
    poisonV (losePlayerPoison g player amount) player = poisonV g player - amount := by
  have afterPool : sharedPoison (losePlayerPoison g player amount) = true := by
    rwa [lose_poison_sharing]
  rw [poisonV, ite_eq_left afterPool, poisonV, ite_eq_left pool, ← shared_poison_seats _ _ afterPool,
    ← shared_poison_seats _ _ pool, lose_poison_same_pool]
  exact lose_player_poison_pool g player amount live

theorem shared_poison_opponent_unchanged (g : Game) (player opponent amount : Nat)
    (pool : sharedPoison g = true) (opposes : teamOf g player ≠ teamOf g opponent) :
    poisonV (losePlayerPoison g player amount) opponent = poisonV g opponent := by
  have afterPool : sharedPoison (losePlayerPoison g player amount) = true := by
    rwa [lose_poison_sharing]
  rw [poisonV, ite_eq_left afterPool, poisonV, ite_eq_left pool, ← shared_poison_seats _ _ afterPool,
    ← shared_poison_seats _ _ pool, lose_poison_same_pool]
  exact lose_player_poison_other_team g player opponent amount pool opposes

private def sharedPoisonExample : Game :=
  let player (poison : Nat) : SB.Pl :=
    { life := 15, poison := poison, drewEmpty := false, lost := false }
  { objs := [], pls := [player 1, player 6, player 0, player 5]
    team := some (fun seat => seat / 2), tshare := true }

example :
    let g := losePlayerPoison sharedPoisonExample 0 4
    (poisonV g 0, poisonV g 1, poisonV g 2) = (3, 3, 5) := by decide

example : poisonV (losePlayerPoison sharedPoisonExample 0 20) 1 = 0 := by decide

/-- Negative holder keys distinguish a player's counters from any permanent's counters. -/
private def playerCounterKey (pl : Nat) : Int := -(Int.ofNat pl + 1)

def stampPlayerKinds (g : Game) (pl : Nat) (kinds : List Nat) : Game :=
  if kinds.isEmpty then g else
    { g with
      fresh := g.fresh + 1
      ext := fun tag => if tag = counterStampTag then
        kinds.map (fun k => [playerCounterKey pl, Int.ofNat k, Int.ofNat g.fresh]) ++
          (g.ext tag).filter (fun row => ! (row.head? == some (playerCounterKey pl) &&
            kinds.any (fun k => row[1]? == some (Int.ofNat k))))
      else g.ext tag }

def playerCounterStamp (g : Game) (pl k : Nat) : Option Nat :=
  if g.pctr pl k = 0 then none else
    ((g.ext counterStampTag).find? (fun row => row.take 2 == [playerCounterKey pl, Int.ofNat k])).bind
      (fun row => row[2]?.map Int.toNat)

/-- 122.1: put n counters of kind k on player pl. -/
def givePC (g : Game) (pl k n : Nat) : Game :=
  if n = 0 then g else
    stampPlayerKinds
      { g with pctr := fun q j => if q = pl ∧ j = k then g.pctr q j + n else g.pctr q j }
      pl [k]

theorem givePC_count (g : Game) (pl k n : Nat) :
    (givePC g pl k n).pctr pl k = g.pctr pl k + n := by
  by_cases zero : n = 0 <;> simp [givePC, stampPlayerKinds, zero]

theorem givePC_stamp (g : Game) (pl k n : Nat) (h : n ≠ 0) :
    (givePC g pl k n).fresh = g.fresh + 1 ∧
      playerCounterStamp (givePC g pl k n) pl k = some g.fresh := by
  have positive : g.pctr pl k + n ≠ 0 := by omega
  simp [playerCounterStamp, givePC_count, positive, givePC, stampPlayerKinds, h]

/-- 107.17: one ticket symbol adds one counter to the player's ticket balance. -/
theorem give_ticket_symbol (g : Game) (pl : Nat) :
    (givePC g pl PK.ticket 1).pctr pl PK.ticket = g.pctr pl PK.ticket + 1 := by
  exact givePC_count g pl PK.ticket 1

/-- 107.14/107.17a/118.3: pay n counters of kind k from player pl (none: can't pay) -/
def payPC (g : Game) (pl k n : Nat) : Option Game :=
  (CR.PlayerCtrPay.payC (g.pctr pl) k n).map fun b => { g with pctr := fun q j => if q = pl then b j else g.pctr q j }

/-- the connection: paying on the game is the standalone payment on the player's bag -/
theorem payPC_bag (g : Game) (pl k n : Nat) (g' : Game) (e : payPC g pl k n = some g') :
    ∃ b, CR.PlayerCtrPay.payC (g.pctr pl) k n = some b ∧ g'.pctr pl = b ∧
      (∀ q, q ≠ pl → g'.pctr q = g.pctr q) ∧ g'.objs = g.objs ∧ g'.pls = g.pls := by
  unfold payPC at e
  cases hb : CR.PlayerCtrPay.payC (g.pctr pl) k n with
  | none => simp [hb] at e
  | some b =>
    simp [hb] at e; subst e
    refine ⟨b, rfl, ?_, ?_, rfl, rfl⟩
    · funext j; simp
    · intro q hq; funext j; simp [hq]

/-- 118.3: a player with fewer than n counters of that kind can't pay -/
theorem payPC_short (g : Game) (pl k n : Nat) (h : g.pctr pl k < n) : payPC g pl k n = none := by
  simp [payPC, CR.PlayerCtrPay.too_few _ _ _ h]

/-- 107.14/107.17a: paying removes exactly n of that kind from that player -/
theorem payPC_removes (g : Game) (pl k n : Nat) (g' : Game) (e : payPC g pl k n = some g') :
    g'.pctr pl k = g.pctr pl k - n := by
  obtain ⟨b, hb, h1, -, -, -⟩ := payPC_bag g pl k n g' e
  have hn : n ≤ g.pctr pl k := by
    unfold CR.PlayerCtrPay.payC at hb; split at hb <;> simp_all
  rw [h1]; exact CR.PlayerCtrPay.removes _ _ _ hn _ hb

/-- energy pays no ticket cost and the other way round; other players untouched -/
theorem payPC_other (g : Game) (pl k n j : Nat) (hj : j ≠ k) (g' : Game) (e : payPC g pl k n = some g') :
    g'.pctr pl j = g.pctr pl j := by
  obtain ⟨b, hb, h1, -, -, -⟩ := payPC_bag g pl k n g' e
  rw [h1]; exact CR.PlayerCtrPay.other_kinds _ _ _ _ hj _ hb

/-- counters given can be paid back: giving n then paying n restores the count -/
theorem give_pay (g : Game) (pl k n : Nat) :
    ∃ g', payPC (givePC g pl k n) pl k n = some g' ∧ g'.pctr pl k = g.pctr pl k := by
  have hle : n ≤ (givePC g pl k n).pctr pl k := by simp [givePC_count]
  cases e : payPC (givePC g pl k n) pl k n with
  | none => simp [payPC, CR.PlayerCtrPay.payC, hle] at e
  | some g' => exact ⟨g', rfl, by rw [payPC_removes _ _ _ _ _ e]; simp [givePC_count]⟩

end CR.Gm

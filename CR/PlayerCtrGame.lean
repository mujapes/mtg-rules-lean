import CR.Game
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

/-- 122.1: put n counters of kind k on player pl -/
def givePC (g : Game) (pl k n : Nat) : Game :=
  { g with pctr := fun q j => if q = pl ∧ j = k then g.pctr q j + n else g.pctr q j }

/-- 107.17: one ticket symbol adds one counter to the player's ticket balance. -/
theorem give_ticket_symbol (g : Game) (pl : Nat) :
    (givePC g pl PK.ticket 1).pctr pl PK.ticket = g.pctr pl PK.ticket + 1 := by
  simp [givePC]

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
  have hle : n ≤ (givePC g pl k n).pctr pl k := by simp [givePC]
  cases e : payPC (givePC g pl k n) pl k n with
  | none => simp [payPC, CR.PlayerCtrPay.payC, hle] at e
  | some g' => exact ⟨g', rfl, by rw [payPC_removes _ _ _ _ _ e]; simp [givePC]⟩

end CR.Gm

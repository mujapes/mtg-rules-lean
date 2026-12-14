import CR.SeatOK
/-!
# 608.2d choices made while an effect resolves, one general form (GAPS 127, 132)

`EffI.choose pl k imp d n feas opts`: player pl picks one of n options (choice key k). The pick
is a loop input (`FIn.order .. ch` sets `Game.picks (pl, k)`, a player only their own). It is read
when the effect runs, against feasibility `feas` in the CURRENT state (`pickC`):
* 608.2d: an impossible option can't be chosen; an illegal pick (out of range or impossible) is
  replaced by the first possible option; `d` when none is possible;
* 701.55b villainous choice (`imp = true`): any option in range may be chosen, impossible or not;
  it then does as much as it can (the option's effect simply runs);
* 701.55d several players facing a villainous choice: the whole choose-and-perform for each player
  one at a time in APNAP order (`villainous`), an exception to 608.2e;
* 701.63a endure N: "create an N/N Spirit token unless you put N +1/+1 counters on it": the
  counters option is impossible once the permanent is gone, so the token is forced; 701.63b
  endure 0 does nothing.
`choose` is an ordinary EffI constructor, so every whole-game theorem (EffI.valid, keeps, back,
valid5, run_seats, run_outside_sub, masking 608.2b, replacement 614.6) covers it.
-/
namespace CR.Choice
open CR CR.Gm CR.GameValid

/-- THEOREM (608.2d): a legal pick is honoured -/
theorem pick_kept (g : Game) (pl k d n : Nat) (imp : Bool) (f : Game → Nat → Bool)
    (hn : g.picks (pl, k) < n) (hf : imp = true ∨ f g (g.picks (pl, k)) = true) :
    pickC g pl k imp d n f = g.picks (pl, k) := by
  unfold pickC
  rw [if_pos]; rcases hf with h | h <;> simp [hn, h]

/-- THEOREM (608.2d): without the villainous exception the option used is always possible in the
current state whenever any option is -/
theorem pick_feasible (g : Game) (pl k d n : Nat) (f : Game → Nat → Bool)
    (hex : ∃ i, i < n ∧ f g i = true) :
    pickC g pl k false d n f < n ∧ f g (pickC g pl k false d n f) = true := by
  unfold pickC
  split
  · rename_i h; simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  · obtain ⟨i, hi, hf⟩ := hex
    cases hfind : (List.range n).find? (f g) with
    | none =>
      have := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi); simp [hf] at this
    | some j =>
      simp only [Option.getD_some]
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hfind), List.find?_some hfind⟩

/-- THEOREM (701.55b): facing a villainous choice the player may take any option in range, even
an impossible one -/
theorem villain_any (g : Game) (pl k d n : Nat) (f : Game → Nat → Bool) (hn : g.picks (pl, k) < n) :
    pickC g pl k true d n f = g.picks (pl, k) := pick_kept g pl k d n true f hn (.inl rfl)

/-- the chosen option's effect is what runs -/
theorem choose_run (g : Game) (pl k d n : Nat) (imp : Bool) (f : Game → Nat → Bool) (o : Nat → EffI) :
    (EffI.choose pl k imp d n f o).run g = (o (pickC g pl k imp d n f)).run g := rfl

/-! ## 805.9 choosing a specific active player during an effect -/

/-- Read the controller's choice at resolution. In a shared turn, only seats
on the current active team are available. -/
def activePlayerRef (g : Game) (ctrl k : Nat) : Nat :=
  if shared g then pickC g ctrl k false g.apl g.pls.length (fun state pl => seatAllowed state state.apl pl)
  else g.apl

def withActivePlayer (ctrl k : Nat) (effect : Nat → EffI) : EffI :=
  .look (fun g => activePlayerRef g ctrl k) effect

theorem activePlayerRef_picks (g : Game) (ctrl k : Nat) (hs : shared g = true)
    (hn : g.picks (ctrl, k) < g.pls.length)
    (he : seatAllowed g g.apl (g.picks (ctrl, k)) = true) :
    activePlayerRef g ctrl k = g.picks (ctrl, k) := by
  simp only [activePlayerRef, hs, ite_true]
  exact pick_kept g ctrl k _ _ false _ hn (.inr he)

theorem activePlayerRef_eligible (g : Game) (ctrl k : Nat) (ha : g.apl < g.pls.length) :
    seatAllowed g g.apl (activePlayerRef g ctrl k) = true := by
  unfold activePlayerRef
  split
  · exact (pick_feasible g ctrl k g.apl g.pls.length
      (fun state pl => seatAllowed state state.apl pl) ⟨g.apl, ha, seatAllowed_self g g.apl⟩).2
  · exact seatAllowed_self g g.apl

theorem withActivePlayer_run (g : Game) (ctrl k : Nat) (effect : Nat → EffI) :
    (withActivePlayer ctrl k effect).run g = (effect (activePlayerRef g ctrl k)).run g := rfl

/-! ## 701.63 endure -/

/-- 701.63a: option 0 = N +1/+1 counters on t (possible only while t is on the battlefield),
option 1 = the N/N Spirit token `tok` (card data) -/
def endure (pl k t N : Nat) (tok : SB.Perm) : EffI :=
  if N = 0 then .prims t [] else
  .choose pl k false 1 2 (fun g i => i != 0 || present g t) (fun i => if i == 0 then .prims t [.plus t N] else .token tok)

/-- THEOREM (701.63a): when the counters are impossible (the permanent is gone) endure always
creates the token, whatever the player picked -/
theorem endure_gone_token (pl k t N : Nat) (tok : SB.Perm) (g : Game) (hN : N ≠ 0) (h : present g t = false) :
    (endure pl k t N tok).run g = (EffI.token tok).run g := by
  have hp : pickC g pl k false 1 2 (fun g i => i != 0 || present g t) = 1 := by
    unfold pickC; split
    · rename_i hc; simp only [h, Bool.or_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hc; omega
    · simp [h, List.range, List.range.loop]
  simp only [endure, hN, if_false, EffI.run, hp]; rfl

/-- THEOREM (701.63a): while the permanent is there, a pick of the counters is honoured -/
theorem endure_counters (pl k t N : Nat) (tok : SB.Perm) (g : Game) (hN : N ≠ 0) (h : present g t = true)
    (hp : g.picks (pl, k) = 0) :
    (endure pl k t N tok).run g = (EffI.prims t [.plus t N]).run g := by
  have : pickC g pl k false 1 2 (fun g i => i != 0 || present g t) = 0 := by
    rw [pick_kept g pl k 1 2 false _ (by omega) (.inr (by simp [h]))]; exact hp
  simp only [endure, hN, if_false, EffI.run, this]; rfl

/-- THEOREM (701.63b): endure 0 does nothing -/
theorem endure_zero (pl k t : Nat) (tok : SB.Perm) (g : Game) : (endure pl k t 0 tok).run g = g := by
  simp [endure, EffI.run, runPrims]

/-! ## 701.55d villainous choice for several players, APNAP -/

/-- APNAP order (101.4) among np seats from the active player -/
def apOrder (np active : Nat) : List Nat := (List.range np).map fun i => (active + i) % np

/-- each player in ps, one at a time: face the choice (701.55b: impossible allowed), perform it,
then the next player chooses in the resulting state -/
def villainEach (k : Nat) (f : Game → Nat → Bool) (o : Nat → Nat → EffI) : List Nat → EffI
  | [] => .prims 0 []
  | pl :: ps => .seq (.choose pl k true 0 2 f (o pl)) (villainEach k f o ps)

/-- 701.55d: the players facing it (faces), in APNAP order -/
def villainous (np active : Nat) (faces : Nat → Bool) (k : Nat) (f : Game → Nat → Bool) (o : Nat → Nat → EffI) : EffI :=
  villainEach k f o ((apOrder np active).filter faces)

theorem apOrder_get (np active i : Nat) (hi : i < np) : (apOrder np active)[i]? = some ((active + i) % np) := by
  simp [apOrder, hi]

/-- THEOREM (101.4): APNAP starts with the active player and lists every seat once -/
theorem apOrder_head (np active : Nat) (h : active < np) : (apOrder np active).head? = some active := by
  have : 0 < np := by omega
  rw [List.head?_eq_getElem?, apOrder_get np active 0 this]; simp [Nat.mod_eq_of_lt h]

theorem apOrder_length (np active : Nat) : (apOrder np active).length = np := by simp [apOrder]

/-- THEOREM (701.55d, exception to 608.2e): the whole process runs player by player: the first
player chooses and performs, and only then the rest choose, in the state that left -/
theorem villain_step (k : Nat) (f) (o : Nat → Nat → EffI) (pl : Nat) (ps : List Nat) (g : Game) :
    (villainEach k f o (pl :: ps)).run g = (villainEach k f o ps).run ((o pl (pickC g pl k true 0 2 f)).run g) := rfl

/-- THEOREM (701.55d): the run is the left fold over the players in order -/
theorem villain_fold (k : Nat) (f) (o : Nat → Nat → EffI) :
    ∀ (ps : List Nat) (g : Game), (villainEach k f o ps).run g =
      ps.foldl (fun g pl => (o pl (pickC g pl k true 0 2 f)).run g) g
  | [], g => by simp [villainEach, EffI.run, runPrims]
  | pl :: ps, g => by rw [villain_step]; exact villain_fold k f o ps _

/-- THEOREM (701.55d): `villainous` follows APNAP order -/
theorem villainous_apnap (np active : Nat) (faces) (k : Nat) (f) (o : Nat → Nat → EffI) (g : Game) :
    (villainous np active faces k f o).run g =
      ((apOrder np active).filter faces).foldl (fun g pl => (o pl (pickC g pl k true 0 2 f)).run g) g :=
  villain_fold k f o _ g

/-! ## whole game: `choose` is an EffI, so the general theorems apply -/

theorem choose_valid (e : EffI) (g : Game) (h : Valid12 g) : Valid12 (e.run g) := EffI.valid e g h

end CR.Choice

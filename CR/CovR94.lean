import CR.GoadGame
import CR.BandingGame
import CR.CovR91
/-!
# R94: one land-drop counter (GAPS 366 A2); goad as attack requirements read from the game
# (unblock-plan row 6: 508.1d, 509.1c, 701.15b-d on the real state); 508.1e banding announcement

Hub batch R94:
* A2 (GAPS 366): `FC.drops` is gone. The loop's land check `mayLandF` reads `Game.tlands`, the counter
  the land move `landC` increments and the untap step's turn-based action resets (CR/CovR92). There is
  one land-drop counter, so the R92 question "is `Game.tlands = FC.drops` a loop invariant" is void.
  LandPlayLoop.counts_one / put_not_played, GameValidAllP6.extra_land_refused / second_land_refused,
  CovR92.may_play_iff are restated on `Game.tlands`; `Pregame.pregame` starts the game with
  `tlands = 0`.
* Row 6: the declaration gate's attack requirements (`DeclGate.DRules.aReqs`, 508.1d) get the goad
  requirements of the CURRENT game: one pair (creature, goading player) per distinct record of
  `Game.goad` (written by the goad effect `CovR91.goadE`, ended at the goader's turn start). Each pair
  gives the two 701.15b requirements "c attacks" and "c attacks a player other than p". The second one
  names a PLAYER (ATgt.pl), as 701.15b says; the Gatherer ruling on goad (local copy
  ~/mtg/rules/extra/rulings_text.txt: "If a creature you control has been goaded by each of your
  opponents, the creature must attack an opponent (rather than a planeswalker or battle)") is then the
  counting result: attacking a planeswalker obeys fewer requirements. (CR/GoadGame took the pair list
  as a free parameter and counted a planeswalker of another player as obeying the second requirement.)

THEOREMS
* 508.1d  `attack_max`: an accepted attack is a possible one, breaks no restriction, and no possible
          declaration that breaks no restriction obeys more requirements (goad included);
* 701.15b `goad_in_reqs`: every goad record in force puts both requirements into the gate;
          `goad_attacks`: if some legal attack obeys every requirement, each goaded creature attacks
          a player other than each of its goaders;
* 701.15c `goad_two_players`: a second player goading the same creature adds two more requirements;
* 701.15d `goad_again_same`: the same player goading it again leaves the requirements as they were;
* 509.1c  `block_max`: the same maximum for block declarations (the gate's blkCands / bReqs);
* 508.1e  `band_announce`: bands are announced only in the declare attackers step, by the active
          player, after the attack; every band formed consists of declared attackers attacking the
          same thing, has at least one creature with banding and at most one without.
          ("bands with other" is not modelled: GAPS 368.)
-/
namespace CR.CovR94
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.DeclGate

/-! ## goad requirements read from the game -/

/-- one step of `dedup`: add x unless it is there already -/
def dstep (acc : List (Nat × Nat)) (x : Nat × Nat) : List (Nat × Nat) :=
  if acc.contains x then acc else acc ++ [x]

/-- keep the first copy of each element (order of first appearance) -/
def dedup (l : List (Nat × Nat)) : List (Nat × Nat) := l.foldl dstep []

theorem dstep_mem (acc : List (Nat × Nat)) (x z : Nat × Nat) : z ∈ dstep acc x ↔ z ∈ acc ∨ z = x := by
  unfold dstep; split
  · rename_i h
    have hx : x ∈ acc := by simpa using h
    constructor
    · exact Or.inl
    · rintro (h1 | h1)
      · exact h1
      · exact h1 ▸ hx
  · rw [List.mem_append, List.mem_singleton]

theorem dedup_mem_aux : ∀ (l acc : List (Nat × Nat)) (z : Nat × Nat),
    z ∈ l.foldl dstep acc ↔ z ∈ acc ∨ z ∈ l
  | [], acc, z => by simp
  | y :: ys, acc, z => by
    rw [List.foldl_cons, dedup_mem_aux ys, dstep_mem, List.mem_cons, or_assoc]

theorem dedup_mem (l : List (Nat × Nat)) (x : Nat × Nat) : x ∈ dedup l ↔ x ∈ l := by
  unfold dedup; rw [dedup_mem_aux]; simp

theorem dedup_snoc (l : List (Nat × Nat)) (x : Nat × Nat) : dedup (l ++ [x]) = dstep (dedup l) x := by
  unfold dedup; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem dedup_snoc_mem (l : List (Nat × Nat)) (x : Nat × Nat) (h : x ∈ l) :
    dedup (l ++ [x]) = dedup l := by
  have hm : x ∈ dedup l := (dedup_mem l x).mpr h
  rw [dedup_snoc]; unfold dstep; simp [hm]

theorem dedup_snoc_new (l : List (Nat × Nat)) (x : Nat × Nat) (h : x ∉ l) :
    dedup (l ++ [x]) = dedup l ++ [x] := by
  have hm : x ∉ dedup l := fun h' => h ((dedup_mem l x).mp h')
  rw [dedup_snoc]; unfold dstep; simp [hm]

/-- the goad designations in force: distinct (creature, goading player) pairs of Game.goad -/
def goadPairs (g : Game) : List (Nat × Nat) := dedup (g.goad.map fun e => (e.1, e.2.1))

/-- 701.15b: "c attacks" -/
def reqAtk (c : Nat) : ADecl → Bool := fun as => as.any (·.1 == c)
/-- 701.15b: "c attacks a player other than p" -/
def reqOther (c p : Nat) : ADecl → Bool :=
  fun as => as.any fun x => x.1 == c && (match x.2 with | .pl q => q != p | _ => false)

def goadReqsG (g : Game) : List (ADecl → Bool) :=
  (goadPairs g).flatMap fun cp => [reqAtk cp.1, reqOther cp.1 cp.2]

/-- the declaration rules D plus the goad requirements of the current game (508.1d data) -/
def withGoadG (D : DRules) : DRules :=
  { D with aReqs := fun s => D.aReqs s ++ goadReqsG s.cc.c.ps.s.g }

/-- THEOREM (508.1d): an accepted attack declaration is one of the possible declarations, breaks no
restriction, and every possible declaration that breaks no restriction obeys at most as many
requirements (goad requirements of the current game included) -/
theorem attack_max (D : DRules) (s : FC) (as : ADecl) (h : gate (withGoadG D) s (.attack as) = true) :
    as ∈ atkCands (withGoadG D) s ∧ D.aRestr s as = true ∧
    ∀ c ∈ atkCands (withGoadG D) s, D.aRestr s c = true →
      Req.count (attackRequirements (withGoadG D) s) c ≤ Req.count (attackRequirements (withGoadG D) s) as := by
  obtain ⟨hm, hx⟩ := gate_atk h
  simp only [Req.maxOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hx
  refine ⟨hm, hx.1, fun c hc hr => ?_⟩
  rcases hx.2 c hc with h1 | h1
  · exact absurd hr (by simp [withGoadG] at h1; simp [h1])
  · exact h1

/-- THEOREM (701.15b): every goad record in force (creature c goaded by player p) puts both of its
requirements, "c attacks" and "c attacks a player other than p", into the attack requirements -/
theorem goad_in_reqs (D : DRules) (s : FC) (e : Nat × Nat × Nat) (he : e ∈ s.cc.c.ps.s.g.goad) :
    reqAtk e.1 ∈ (withGoadG D).aReqs s ∧ reqOther e.1 e.2.1 ∈ (withGoadG D).aReqs s := by
  have hp : (e.1, e.2.1) ∈ goadPairs s.cc.c.ps.s.g := by
    rw [goadPairs, dedup_mem]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  simp only [withGoadG, goadReqsG, List.mem_append, List.mem_flatMap]
  exact ⟨Or.inr ⟨_, hp, by simp⟩, Or.inr ⟨_, hp, by simp⟩⟩

/-- THEOREM (701.15b + 508.1d): if some attack that breaks no restriction obeys every requirement,
the accepted attack has every goaded creature attacking a PLAYER other than each player who goaded it -/
theorem goad_attacks (D : DRules) (s : FC) (as c : ADecl)
    (h : gate (withGoadG D) s (.attack as) = true)
    (hc : c ∈ atkCands (withGoadG D) s) (hl : D.aRestr s c = true)
    (hall : Req.count (attackRequirements (withGoadG D) s) c = (attackRequirements (withGoadG D) s).length) :
    ∀ e ∈ s.cc.c.ps.s.g.goad, ∃ x ∈ as, x.1 = e.1 ∧ ∃ q, x.2 = .pl q ∧ q ≠ e.2.1 := by
  have hm := accepted_max (withGoadG D) s as c h hc hl hall
  have ha := GoadGame.all_obeyed _ _ hm
  intro e he
  have h2 := ha _ (List.mem_append_left _ (goad_in_reqs D s e he).2)
  simp only [reqOther, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨x, hx, h1, h3⟩ := h2
  refine ⟨x, hx, h1, ?_⟩
  revert h3; cases x.2 with
  | pl q => intro h3; exact ⟨q, rfl, by simpa using h3⟩
  | pw _ => simp
  | battle _ => simp

/-- THEOREM (701.15c): another player goading the same creature creates additional combat
requirements: two more, "c attacks" and "c attacks a player other than q" -/
theorem goad_two_players (c q : Nat) (g : Game) (hn : (c, q) ∉ goadPairs g) :
    goadReqsG ((CovR91.goadE c q).run g) = goadReqsG g ++ [reqAtk c, reqOther c q] := by
  have hn' : (c, q) ∉ g.goad.map (fun e => (e.1, e.2.1)) := by
    rw [goadPairs, dedup_mem] at hn; exact hn
  simp only [goadReqsG, goadPairs, CovR91.goadE, EffI.run, CovR91.goadG, List.map_append,
    List.map_cons, List.map_nil]
  rw [dedup_snoc_new _ _ hn', List.flatMap_append]
  simp

/-- THEOREM (701.15d): once player p has goaded creature c, p goading it again has no effect on the
combat requirements: the goad requirements of the game are exactly as before -/
theorem goad_again_same (c p : Nat) (g : Game) (hp : (c, p) ∈ goadPairs g) :
    goadReqsG ((CovR91.goadE c p).run g) = goadReqsG g := by
  have hp' : (c, p) ∈ g.goad.map (fun e => (e.1, e.2.1)) := by
    rw [goadPairs, dedup_mem] at hp; exact hp
  have e : goadPairs ((CovR91.goadE c p).run g) = goadPairs g := by
    simp only [goadPairs, CovR91.goadE, EffI.run, CovR91.goadG, List.map_append, List.map_cons,
      List.map_nil]
    exact dedup_snoc_mem _ _ hp'
  simp only [goadReqsG]; rw [e]

/-! ## 509.1c block requirements -/

/-- THEOREM (509.1c): an accepted block declaration is one of the possible ones (509.1a pairs),
breaks no restriction, and every possible declaration that breaks no restriction obeys at most as
many requirements -/
theorem block_max (D : DRules) (s : FC) (B : BDecl) (h : gate D s (.block B) = true) :
    B ∈ blkCands s ∧ D.bRestr s B = true ∧
    ∀ c ∈ blkCands s, D.bRestr s c = true → Req.count (D.bReqs s) c ≤ Req.count (D.bReqs s) B := by
  obtain ⟨hm, hx⟩ := gate_blk h
  simp only [Req.maxOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hx
  refine ⟨hm, hx.1, fun c hc hr => ?_⟩
  rcases hx.2 c hc with h1 | h1
  · rw [hr] at h1; cases h1
  · exact h1

/-! ## 508.1e banding announcement -/

theorem addBand_len (g : Game) (atk : List Nat) (dfd : Nat → ATgt) :
    ∀ (bs acc : List (List Nat)), (∀ b ∈ acc, 2 ≤ b.length) →
      ∀ b ∈ bs.foldl (addBand g atk dfd) acc, 2 ≤ b.length
  | [], acc, h => h
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply addBand_len g atk dfd xs
    intro b hb
    unfold addBand at hb; split at hb
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases List.mem_append.mp hb with hb | hb
      · exact h b hb
      · rw [List.mem_singleton.mp hb]; exact hc.1.1.1.1.1
    · exact h b hb

/-- a band with at least two creatures and at most one without banding has a creature with banding -/
theorem has_banding (bd : Nat → Bool) (b : List Nat) (h2 : 2 ≤ b.length)
    (hb : Band.bandOK bd b = true) : ∃ a ∈ b, bd a = true := by
  refine Classical.byContradiction fun hn => ?_
  have hall : ∀ a ∈ b, (!bd a) = true := by
    intro a ha; cases e : bd a
    · rfl
    · exact absurd ⟨a, ha, e⟩ hn
  have : b.filter (fun a => !bd a) = b := List.filter_eq_self.mpr hall
  simp only [Band.bandOK, decide_eq_true_eq] at hb
  rw [this] at hb; omega

variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- THEOREM (508.1e): the band announcement is made only in the declare attackers step, by the active
player (outside that step the input changes nothing); every band it forms consists of declared
attackers attacking the same thing, with at least one creature that has banding and at most one
without (so with no banding creature among the attackers no band is formed) -/
theorem band_announce (s : FC) (bs : List (List Nat)) (hd : s.cc.c.ps.stepDone = false) :
    (s.pos.step ≠ .attackers → fcstep R ctr cpy dest tgt legal X a s (.band bs) = s) ∧
    (s.pos.step = .attackers → fcstep R ctr cpy dest tgt legal X a s (.band bs) =
      { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
                        (.band s.pos.active bs) s.cc }) ∧
    ∀ band ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.band s.pos.active bs) s.cc).bands,
      (∀ x ∈ band, x ∈ s.cc.atk) ∧ (∀ x ∈ band, ∀ y ∈ band, s.cc.dfd x = s.cc.dfd y) ∧
      (∃ x ∈ band, (permOf s.cc.c.ps.s.g x).any (·.has SB.Flag.banding) = true) ∧
      Band.bandOK (fun x => (permOf s.cc.c.ps.s.g x).any (·.has SB.Flag.banding)) band = true := by
  refine ⟨fun hs => by simp [fcstep, hd, hs], fun hs => by simp [fcstep, hd, hs], ?_⟩
  intro band hb
  have hok := BandingGame.bands_ok R ctr cpy dest tgt legal X s.pos.active bs s.cc band hb
  have hl : 2 ≤ band.length := by
    simp only [CMove.apply0] at hb
    exact addBand_len _ _ _ bs [] (fun _ h => absurd h List.not_mem_nil) band hb
  refine ⟨?_, ?_, has_banding _ band hl hok.2.2, hok.2.2⟩
  · intro x hx; simpa [CMove.apply0] using hok.1 x hx
  · intro x hx y hy; simpa [CMove.apply0] using hok.2.1 x hx y hy

end CR.CovR94

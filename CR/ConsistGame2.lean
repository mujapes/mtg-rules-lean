import CR.DeclGate
/-!
# More consistency pairs over the real game loop (PLAN goal 2)

## 104.3c vs 704.5b (HOLES #16): when does drawing lose?
104.3c: a player required to draw more cards than are left in their library loses.
704.5b: a player who attempted to draw from an empty library loses (SBA).
In the real loop (`drawG`, which flags `drewEmpty`, read by the SBA `loses`) the two never
disagree for any number of plain draws:
* `draws_agree` : after n draws the 704.5b flag is set iff it was already set or the library
                  held fewer than n cards (104.3c)

## 101.2 "can't beats can": defender (702.3b) vs haste (702.10b) / summoning sickness (302.6)
* `gate_attackers_eligible` : every creature in an accepted attack is an untapped creature of the
                              active player, not summoning sick unless it has haste, and
                              without defender (can't attack wins over haste's "can")
* `haste_allows`            : the "can" side is real: a hasty untapped creature of the active
                              player without defender is eligible even when summoning sick

## 508.1c/509.1b restrictions vs 508.1d/509.1c requirements
* `restriction_beats_requirement_atk` / `_blk` : an accepted declaration never breaks a
  restriction, whatever requirements say, and obeys as many requirements as any legal one
-/
namespace CR.ConsistGame2
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.DeclGate

/-! ## 104.3c vs 704.5b -/

def libC (ap : Nat) (l : List GO) : Nat := (l.filter (isLib ap)).length

def flag (ap : Nat) (g : Game) : Bool := (g.pls[ap]?).any (·.drewEmpty)

def drawsG (ap : Nat) : Nat → Game → Game
  | 0, g => g
  | n + 1, g => drawsG ap n (drawG ap g)

theorem drawL_none (ap f : Nat) : ∀ (l : List GO), drawL ap f l = none → libC ap l = 0
  | [], _ => rfl
  | o :: os, h => by
    unfold drawL at h
    split at h
    · cases h
    · rename_i hn
      cases hd : drawL ap f os with
      | none =>
        have := drawL_none ap f os hd
        simp only [libC, List.filter_cons, hn] at this ⊢
        simpa using this
      | some r => simp [hd] at h

theorem drawL_some (ap f : Nat) : ∀ (l : List GO) r, drawL ap f l = some r → libC ap r.1 + 1 = libC ap l
  | [], _, h => by simp [drawL] at h
  | o :: os, r, h => by
    unfold drawL at h
    split at h
    · rename_i hy
      cases h
      rw [libC, libC, List.filter_cons_of_pos hy, List.filter_cons_of_neg (by simp [isLib])]
      simp
    · rename_i hn
      cases hd : drawL ap f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        have := drawL_some ap f os r' hd
        simp only [libC, List.filter_cons, hn] at this ⊢
        simpa using this

theorem flag_drawG_none (ap : Nat) (g : Game) (hl : ap < g.pls.length) (h : drawL ap g.fresh g.objs = none) :
    flag ap (drawG ap g) = true := by
  simp [flag, drawG, h, List.getElem?_modify, hl]

theorem flag_drawG_some (ap : Nat) (g : Game) (r) (h : drawL ap g.fresh g.objs = some r) :
    flag ap (drawG ap g) = flag ap g ∧ libC ap (drawG ap g).objs + 1 = libC ap g.objs ∧
      (drawG ap g).pls.length = g.pls.length := by
  refine ⟨?_, ?_, ?_⟩
  · simp [flag, drawG, drawEvG, h]
  · simp only [drawG, drawEvG, h]; exact drawL_some ap _ _ r h
  · simp [drawG, drawEvG, h]

theorem drawG_len (ap : Nat) (g : Game) : (drawG ap g).pls.length = g.pls.length := by
  unfold drawG; split <;> simp [drawEvG]

theorem drawsG_len (ap : Nat) : ∀ n (g : Game), (drawsG ap n g).pls.length = g.pls.length
  | 0, _ => rfl
  | n + 1, g => by simp only [drawsG]; rw [drawsG_len ap n, drawG_len]

theorem flag_mono (ap : Nat) : ∀ n (g : Game), ap < g.pls.length → flag ap g = true → flag ap (drawsG ap n g) = true
  | 0, _, _, h => h
  | n + 1, g, hl, h => by
    simp only [drawsG]
    apply flag_mono ap n _ (by rw [drawG_len]; exact hl)
    cases hd : drawL ap g.fresh g.objs with
    | none => exact flag_drawG_none ap g hl hd
    | some r => rw [(flag_drawG_some ap g r hd).1]; exact h

/-- THEOREM (HOLES #16, 104.3c vs 704.5b agree): after n draws the 704.5b flag is set iff it was
already set or the library held fewer than n cards -/
theorem draws_agree (ap : Nat) : ∀ n (g : Game), ap < g.pls.length →
    (flag ap (drawsG ap n g) = true ↔ flag ap g = true ∨ libC ap g.objs < n)
  | 0, g, _ => by simp [drawsG]
  | n + 1, g, hl => by
    simp only [drawsG]
    cases hd : drawL ap g.fresh g.objs with
    | none =>
      have h0 := drawL_none ap _ _ hd
      have := flag_mono ap n _ (by rw [drawG_len]; exact hl) (flag_drawG_none ap g hl hd)
      simp [this, h0]
    | some r =>
      obtain ⟨hf, hc, hlen⟩ := flag_drawG_some ap g r hd
      rw [draws_agree ap n _ (by rw [hlen]; exact hl), hf]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · right; omega
      · rintro (h | h)
        · exact Or.inl h
        · right; omega

/-! ## 101.2: defender vs haste -/

theorem opts_mem (ts : List ATgt) : ∀ (cs : List Nat) (d : ADecl), d ∈ opts ts cs → ∀ x ∈ d, x.1 ∈ cs ∧ x.2 ∈ ts
  | [], d, h, x, hx => by simp [opts] at h; subst h; cases hx
  | c :: cs, d, h, x, hx => by
    simp only [opts, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with h | ⟨t, ht, d', hd', rfl⟩
    · have := opts_mem ts cs d h x hx; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨List.mem_cons_self .., ht⟩
      · have := opts_mem ts cs d' hd' x hx; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- THEOREM (101.2, 702.3b vs 702.10b, 302.6): every creature in an accepted attack is an
untapped creature of the active player, without defender, not summoning sick unless hasty -/
theorem gate_attackers_eligible (D : DRules) (s : FC) (as : ADecl) (h : gate D s (.attack as) = true)
    (x : Nat × ATgt) (hx : x ∈ as) :
    ∃ o ∈ s.cc.c.ps.s.g.objs, o.p.id = x.1 ∧ onBf o = true ∧ o.p.isCreature = true ∧
      seatAllowed s.cc.c.ps.s.g s.pos.active o.p.ctrl = true ∧ o.p.tapped = false ∧
      (o.p.has SB.Flag.sick = false ∨ (kw6 s.cc.c.ps.s.g o).testBit SB.Flag.haste = true) ∧
      (kw6 s.cc.c.ps.s.g o).testBit SB.Flag.defender = false := by
  have hc := (opts_mem _ _ as ((mem_atkCands D s as).mp (gate_atk h).1).1 x hx).1
  have hm := (List.mem_filter.mp hc).1
  simp only [eligible, List.mem_map, List.mem_filter] at hm
  obtain ⟨o, ⟨ho, hc⟩, hid⟩ := hm
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc.1
  refine ⟨o, ho, hid, h1.2, h2, h3, h4, ?_, h6⟩
  rcases h5 with h5 | h5
  · left; simpa using h5
  · right; exact h5

/-- THEOREM (702.10b): the "can" side holds: a hasty untapped creature of the active player
without defender may attack even while summoning sick -/
theorem haste_allows (g : Game) (ap : Nat) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true)
    (hc : o.p.isCreature = true) (hp : seatAllowed g ap o.p.ctrl = true) (ht : o.p.tapped = false)
    (hh : (kw6 g o).testBit SB.Flag.haste = true) (hd : (kw6 g o).testBit SB.Flag.defender = false)
    (hn : o.p.hasType SB.CT.battle = false) (free : detained g o.p.id = false) :
    o.p.id ∈ eligible g ap := by
  simp only [eligible, List.mem_map, List.mem_filter]
  refine ⟨o, ⟨ho, ?_⟩, rfl⟩
  simp [hb, hc, hp, ht, hn, free]
  exact ⟨Or.inr hh, hd⟩

/-! ## restrictions vs requirements -/

/-- THEOREM (508.1c vs 508.1d): an accepted attack obeys every restriction, and no legal
candidate obeys more requirements -/
theorem restriction_beats_requirement_atk (D : DRules) (s : FC) (as : ADecl) (h : gate D s (.attack as) = true) :
    D.aRestr s as = true ∧ ∀ c ∈ atkCands D s, D.aRestr s c = true →
      Req.count (attackRequirements D s) c ≤ Req.count (attackRequirements D s) as := by
  have hm := (gate_atk h).2
  simp only [Req.maxOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hm
  refine ⟨hm.1, fun c hc hr => ?_⟩
  rcases hm.2 c hc with h1 | h1
  · rw [hr] at h1; cases h1
  · exact h1

/-- THEOREM (509.1b vs 509.1c): the same for blocks -/
theorem restriction_beats_requirement_blk (D : DRules) (s : FC) (B : BDecl) (h : gate D s (.block B) = true) :
    D.bRestr s B = true ∧ ∀ c ∈ blkCands s, D.bRestr s c = true →
      Req.count (D.bReqs s) c ≤ Req.count (D.bReqs s) B := by
  have hm := (gate_blk h).2
  simp only [Req.maxOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hm
  refine ⟨hm.1, fun c hc hr => ?_⟩
  rcases hm.2 c hc with h1 | h1
  · rw [hr] at h1; cases h1
  · exact h1

end CR.ConsistGame2

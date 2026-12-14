import CR.GameMain
set_option linter.deprecated false
/-!
# What a settled board looks like (704.5, 117.5), in every reachable game state

Whenever a player could receive priority in any game reachable from a fresh start
(`no_invalid_game_state_ever` gives `Settled`), no state-based action applies, so:
* 704.5g/h no creature without indestructible has lethal or deathtouch damage
* 704.5i     no planeswalker has 0 loyalty
* 704.5v     no Siege without a pending trigger has 0 defense
* 704.5j     no player controls two legendary permanents with the same name
-/
namespace CR.SettledBoard
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

theorem nodies (g : Game) (h : Gm.applies g = false) : ∀ o ∈ (bfView g).bf, SB.dies (bfView g) o = false := by
  intro o ho
  simp only [Gm.applies, SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.1.1.1.2 o ho

/-- 704.5g/h: on a settled board a creature without indestructible has less damage than toughness
and no deathtouch damage -/
theorem settled_lethal (g : Game) (h : Gm.applies g = false) (o : SB.Perm) (ho : o ∈ (bfView g).bf)
    (hc : o.isCreature = true) (hi : o.has SB.Flag.indestr = false)
    (hn : (bfView g).nodest o.id = false) :   -- R7: no row replaces its destruction by nothing (614.17)
    (o.damage : Int) < o.tough ∧ o.dt = false := by
  have hd := nodies g h o ho
  have ht := settled_tough g h o ho hc
  have hi' : o.kw.testBit SB.Flag.indestr = false := by simpa [SB.Perm.has] using hi
  refine ⟨?_, ?_⟩
  · by_cases hlt : o.tough ≤ (o.damage : Int)
    · have hx : SB.dies (bfView g) o = true := by simp [SB.dies, hc, hi, hi', ht, hlt, hn]
      rw [hd] at hx; cases hx
    · omega
  · cases hdt : o.dt
    · rfl
    · have hx : SB.dies (bfView g) o = true := by simp [SB.dies, hc, hi, hi', ht, hdt, hn]
      rw [hd] at hx; cases hx

/-- 704.5i: on a settled board no planeswalker has 0 loyalty -/
theorem settled_pw (g : Game) (h : Gm.applies g = false) (o : SB.Perm) (ho : o ∈ (bfView g).bf)
    (hp : o.pw = true) : o.loyalty ≠ 0 := by
  intro h0
  have hd := nodies g h o ho
  simp [SB.dies, hp, h0] at hd

/-- 704.5v: on a settled board no Siege (without a pending chapter-style trigger) has 0 defense -/
theorem settled_siege (g : Game) (h : Gm.applies g = false) (o : SB.Perm) (ho : o ∈ (bfView g).bf)
    (hs : o.siege = true) (hp : o.chapterPending = false) : o.defense ≠ 0 := by
  intro h0
  have hd := nodies g h o ho
  simp [SB.dies, hs, hp, h0] at hd

theorem before_total (G : SB.G) (a b : SB.Perm) (hne : a.id ≠ b.id) :
    SB.before G a b = true ∨ SB.before G b a = true := by
  simp only [SB.before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

theorem legend_dies_matching (G : SB.G) (a b : SB.Perm) (hb : b ∈ G.bf) (hla : a.isLegendary = true) (hlb : b.isLegendary = true)
    (hn : SB.sameNmVia G.nameClass b.name a.name = true) (hc : b.ctrl = a.ctrl) (hbf : SB.before G b a = true) : SB.dies G a = true := by
  unfold SB.dies
  have : (a.isLegendary && G.bf.any fun o' => o'.isLegendary && SB.sameNmVia G.nameClass o'.name a.name && o'.ctrl == a.ctrl && SB.before G o' a) = true := by
    simp only [hla, Bool.true_and, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨b, hb, ⟨⟨⟨hlb, hn⟩, hc⟩, hbf⟩⟩
  simp [this]

theorem legend_dies (G : SB.G) (a b : SB.Perm) (hb : b ∈ G.bf) (hla : a.isLegendary = true) (hlb : b.isLegendary = true)
    (hn : b.name = a.name) (hc : b.ctrl = a.ctrl) (hbf : SB.before G b a = true) (hz : a.name ≠ 0) :
    SB.dies G a = true :=
  legend_dies_matching G a b hb hla hlb (by simp [SB.sameNmVia, hn, hz]) hc hbf

/-- 704.5j: on a settled board no player controls two legendary permanents with the same name -/
theorem settled_legend (g : Game) (h : Gm.applies g = false) (a b : SB.Perm)
    (ha : a ∈ (bfView g).bf) (hb : b ∈ (bfView g).bf) (hla : a.isLegendary = true) (hlb : b.isLegendary = true)
    (hn : a.name = b.name) (hc : a.ctrl = b.ctrl) (hz : a.name ≠ 0) : a.id = b.id := by
  by_cases e : a.id = b.id
  · exact e
  exfalso; have hne := e
  rcases before_total (bfView g) a b hne with h1 | h1
  · have := legend_dies _ b a ha hlb hla hn hc h1 (hn ▸ hz)
    rw [nodies g h b hb] at this; cases this
  · have := legend_dies _ a b hb hla hlb hn.symm hc.symm h1 hz
    rw [nodies g h a ha] at this; cases this

/-- THEOREM: in every game reachable from a fresh start, whenever a player could receive
priority, the board is settled in all four senses above -/
theorem reachable_board (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn)
    (hp : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    let g := (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
    (∀ o ∈ (bfView g).bf, o.isCreature = true → o.has SB.Flag.indestr = false → (bfView g).nodest o.id = false → (o.damage : Int) < o.tough ∧ o.dt = false) ∧
    (∀ o ∈ (bfView g).bf, o.pw = true → o.loyalty ≠ 0) ∧
    (∀ o ∈ (bfView g).bf, o.siege = true → o.chapterPending = false → o.defense ≠ 0) ∧
    (∀ x ∈ (bfView g).bf, ∀ y ∈ (bfView g).bf, x.isLegendary = true → y.isLegendary = true →
      x.name = y.name → x.ctrl = y.ctrl → x.name ≠ 0 → x.id = y.id) := by
  have hg := (no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is).2.2.1 hp
  intro g
  exact ⟨fun o ho hc hi hn => settled_lethal _ hg.1 o ho hc hi hn,
         fun o ho hpw => settled_pw _ hg.1 o ho hpw,
         fun o ho hsg hcp => settled_siege _ hg.1 o ho hsg hcp,
         fun x hx y hy hlx hly hn hc hz => settled_legend _ hg.1 x y hx hy hlx hly hn hc hz⟩

end CR.SettledBoard

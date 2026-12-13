import CR.Game
import CR.GameSpell
/-!
# CR 702.150a compleated / 107.4f Phyrexian mana (R42, GAPS 338 (4))
107.4f: a Phyrexian symbol is paid with one mana of its colour or 2 life. Cost.phy holds the
symbols by colour; `lf` (≤ phy per colour) is the caster's choice of symbols paid with life.
702.150a: the permanent enters with two fewer loyalty counters per symbol paid with life,
read from Game.phyl (written by `phyMark`; castC wiring is the next hub pass).
-/
namespace CR.Gm
open CR

/-- lf ≤ phy colourwise -/
def phyLE (lf phy : Mana) : Prop := lf.w ≤ phy.w ∧ lf.u ≤ phy.u ∧ lf.b ≤ phy.b ∧ lf.r ≤ phy.r ∧ lf.g ≤ phy.g ∧ lf.c ≤ phy.c

/-- 107.4f: the mana part after choosing lf symbols paid with life (the rest become coloured symbols) -/
def phyMana (k : Cost) (lf : Mana) : Cost :=
  { k with colored := ⟨k.colored.w + (k.phy.w - lf.w), k.colored.u + (k.phy.u - lf.u), k.colored.b + (k.phy.b - lf.b),
      k.colored.r + (k.phy.r - lf.r), k.colored.g + (k.phy.g - lf.g), k.colored.c + (k.phy.c - lf.c)⟩, phy := {} }

/-- 107.4f: life paid -/
def phyLife (lf : Mana) : Nat := 2 * lf.total

/-- R42: record on the spell about to get id sp how many symbols were paid with life -/
def phyMark (sp n : Nat) (g : Game) : Game := { g with phyl := (sp, n) :: g.phyl }

def phyPaid (g : Game) (sp : Nat) : Nat := ((g.phyl.find? (·.1 == sp)).map (·.2)).getD 0

/-- 702.150a: loyalty the permanent from spell sp enters with -/
def compLoy (printed : Nat) (g : Game) (sp : Nat) : Nat := printed - 2 * phyPaid g sp

/-- THEOREM 107.4f: every Phyrexian symbol is paid exactly once: as mana or as life -/
theorem phy_split (k : Cost) (lf : Mana) (h : phyLE lf k.phy) :
    (phyMana k lf).colored.total + lf.total = k.colored.total + k.phy.total ∧ (phyMana k lf).phy = {} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, rfl⟩; simp only [phyMana, Mana.total]; omega

/-- no life paid: the plain colour cost -/
theorem phy_nolife (k : Cost) : (phyMana k {}).colored.total = k.colored.total + k.phy.total := by
  simp [phyMana, Mana.total]; omega

/-- THEOREM 702.150a: two fewer loyalty counters per symbol paid with life -/
theorem compLoy_mark (p sp n : Nat) (g : Game) : compLoy p (phyMark sp n g) sp = p - 2 * n := by
  simp [compLoy, phyMark, phyPaid]

/-- no record (no Phyrexian symbol paid with life): printed loyalty -/
theorem compLoy_none (p sp : Nat) (g : Game) (h : ∀ e ∈ g.phyl, e.1 ≠ sp) : compLoy p g sp = p := by
  have : g.phyl.find? (·.1 == sp) = none := by
    rw [List.find?_eq_none]; intro e he; simpa using h e he
  simp [compLoy, phyPaid, this]

/-! ## R44: castC wiring (hub GameValidAllP4 imports this leaf)
Choice channel: Game.ext row under tag 2 `[pl, w, u, b, r, g, c]` = how many Phyrexian symbols of each
colour player pl pays with life (written by any special action, FIn.sa / Ext.put); the latest row
counts, clamped to the cost's symbols. No row: every symbol is paid with mana. -/

/-- ext tag of the Phyrexian life choice -/
def phyTag : Nat := 87   -- R8: was 2 (collided with 702.179 speed rows, KwSpeed.spTag)

def rowMana : List Int → Mana
  | [_, w, u, b, r, g, c] => ⟨w.toNat, u.toNat, b.toNat, r.toNat, g.toNat, c.toNat⟩
  | _ => {}

/-- the caster's standing choice (latest row for pl) -/
def phyCh (g : Game) (pl : Nat) : Mana :=
  match ((g.ext phyTag).filter (fun r => r.head? == some (pl : Int))).getLast? with
  | some r => rowMana r
  | none => {}

/-- clamp a choice to the cost's symbols (phyLE by construction) -/
def phyClamp (lf phy : Mana) : Mana := ⟨min lf.w phy.w, min lf.u phy.u, min lf.b phy.b, min lf.r phy.r, min lf.g phy.g, min lf.c phy.c⟩

theorem phyClamp_le (lf phy : Mana) : phyLE (phyClamp lf phy) phy := by
  simp only [phyLE, phyClamp]; omega

/-- 107.4f on the cast: the cost castC charges (no Phyrexian symbol: unchanged) -/
def phyC (k : Cost) (lf : Mana) : Cost := if k.phy = {} then k else phyMana k (phyClamp lf k.phy)

theorem phyC_default (k : Cost) (lf : Mana) (h : k.phy = {}) : phyC k lf = k := by simp [phyC, h]

/-- symbols of cost k paid with life under choice lf -/
def phyN (k : Cost) (lf : Mana) : Nat := (phyClamp lf k.phy).total

theorem phyN_default (k : Cost) (lf : Mana) (h : k.phy = {}) : phyN k lf = 0 := by
  simp [phyN, phyClamp, h, Mana.total]

def lifeP (g : Game) (pl : Nat) : Int := match g.pls[pl]? with | some p => p.life | none => 0

/-- 119.4: life can be paid only if the total is at least that amount (0 always) -/
def phyOK (g : Game) (pl n : Nat) : Bool := n == 0 || decide ((2 * n : Int) ≤ lifeV g pl)

/-- R45 (601.2b/107.4f: the choice is made per spell as it is cast): the cast uses up the caster's
choice rows; other players' rows and other tags stay -/
def phyClr (pl : Nat) (g : Game) : Game :=
  { g with ext := fun t => if t = phyTag then (g.ext t).filter (fun r => r.head? != some (pl : Int)) else g.ext t }

/-- R10 (item 2, 119.4 + 614.1, HOLES R9: replacement effects can alter the payment of costs): the life a player
pays is a life-loss event offered to the one replacement step; the cost still counts as paid. Replaced by
nothing: no loss; a smaller / larger loss: that loss; turned into anything else (a gain, another player): not
applied, the payment as written (OWN CALL, like the sacrifice destinations) -/
def phyLoss (g : Game) (pl n : Nat) : Int :=
  match ReplGame.replG g (.prim pl (.life pl (-(2 * n : Int)))) with
  | none => 0
  | some (.prim _ (.life p d)) => if p = pl ∧ d ≤ 0 then d else -(2 * n : Int)
  | some _ => -(2 * n : Int)

theorem phyLoss_written (g : Game) (pl n : Nat)
    (h : ReplGame.replG g (.prim pl (.life pl (-(2 * n : Int)))) = some (.prim pl (.life pl (-(2 * n : Int))))) :
    phyLoss g pl n = -(2 * n : Int) := by
  simp [phyLoss, h] <;> omega

/-- consume the caster's choice, pay 2 life per symbol chosen and mark the spell about to get id g.fresh -/
def phyG (pl n : Nat) (g0 : Game) : Game :=
  if n = 0 then phyClr pl g0
  else
    let d := phyLoss g0 pl n
    let cleared := phyClr pl g0
    let after := ReplGame.wbG (ReplGame.traceG g0 (.prim pl (.life pl (-(2 * n : Int))))) g0
    phyMark g0.fresh n
      { cleared with
        pls := g0.pls.modify pl fun p => { p with life := p.life + d }
        evs := if d = 0 then g0.evs else g0.evs ++ [.lifeChg pl d]
        ext := fun k => if k = ReplGame.rTag then after.ext k else cleared.ext k }

theorem phyG_objs (pl n : Nat) (g : Game) : (phyG pl n g).objs = g.objs ∧ (phyG pl n g).fresh = g.fresh := by
  unfold phyG; split <;> simp [phyMark, phyClr]

theorem phyG_zero (pl : Nat) (g : Game) : phyG pl 0 g = phyClr pl g := by simp [phyG]

theorem phyClr_used (pl : Nat) (g : Game) : phyCh (phyClr pl g) pl = {} := by
  have : ((phyClr pl g).ext phyTag).filter (fun r => r.head? == some (pl : Int)) = [] := by
    simp only [phyClr, ite_true, List.filter_filter]
    rw [List.filter_eq_nil_iff]; intro r _; by_cases hr : r.head? = some (pl : Int) <;> simp [hr]
  simp [phyCh, this]

/-- THEOREM R45: after a cast the caster has no standing choice -/
theorem phyG_used (pl n : Nat) (g : Game) : phyCh (phyG pl n g) pl = {} := by
  unfold phyG; split
  · exact phyClr_used pl g
  · exact phyClr_used pl g

/-- THEOREM R45: the next cast with no new choice pays all mana (charged cost: every symbol as
coloured mana, no life) -/
theorem phy_next_mana (k : Cost) (pl n : Nat) (g : Game) :
    phyC k (phyCh (phyG pl n g) pl) = (if k.phy = {} then k else phyMana k {}) ∧ phyN k (phyCh (phyG pl n g) pl) = 0 := by
  rw [phyG_used]
  have : phyClamp {} k.phy = {} := by simp [phyClamp]
  refine ⟨by simp [phyC, this], by simp [phyN, this, Mana.total]⟩

theorem phyClr_other (pl q : Nat) (g : Game) (h : q ≠ pl) : phyCh (phyClr pl g) q = phyCh g q := by
  simp only [phyCh, phyClr, ite_true, List.filter_filter]
  congr 2; apply List.filter_congr; intro r _
  cases hr : r.head? == some (q : Int)
  · simp
  · have : r.head? = some (q : Int) := by simpa using hr
    simp [this]; omega

/-- other players' choices survive a cast -/
theorem phyG_other (pl q n : Nat) (g : Game) (h : q ≠ pl) : phyCh (phyG pl n g) q = phyCh g q := by
  unfold phyG; split
  · exact phyClr_other pl q g h
  · exact phyClr_other pl q g h

/-- THEOREM 107.4f: the caster pays 2 life per symbol paid with life -/
theorem phyG_life (pl n : Nat) (g : Game) (hp : pl < g.pls.length) :
    lifeP (phyG pl n g) pl = lifeP g pl + (if n = 0 then 0 else phyLoss g pl n) := by
  by_cases hn : n = 0
  · subst hn; simp [phyG, phyClr, lifeP]
  · simp [phyG, hn, lifeP, phyMark, phyClr, List.getElem?_modify, List.getElem?_eq_getElem hp]

/-- The replacement row selected for a nonzero Phyrexian payment writes back
even if its rewrite leaves no life-loss event. -/
theorem phyG_replacement_store (pl n : Nat) (g : Game) (h : n ≠ 0) :
    (phyG pl n g).ext ReplGame.rTag =
      (ReplGame.wbG (ReplGame.traceG g (.prim pl (.life pl (-(2 * n : Int))))) g).ext ReplGame.rTag := by
  simp [phyG, h, phyMark]

/-- 119.3: a Phyrexian payment emits the actual life change after replacement. -/
theorem phyG_life_event (pl n : Nat) (g : Game) (hn : n ≠ 0) :
    (phyG pl n g).evs =
      if phyLoss g pl n = 0 then g.evs else g.evs ++ [.lifeChg pl (phyLoss g pl n)] := by
  simp [phyG, hn, phyMark]

/-- 810.9a: in a shared-life team, affordability uses the team total. -/
theorem phyOK_shared_life (pl n : Nat) (g : Game) (h : shared g = true) :
    phyOK g pl n = (n == 0 || decide ((2 * n : Int) ≤ teamLife g pl)) := by
  simp [phyOK, lifeV, h]

/-- THEOREM 119.4: short of life, the payment is refused -/
theorem phyOK_short (g : Game) (pl n : Nat) (hn : 0 < n) (h : lifeV g pl < 2 * n) : phyOK g pl n = false := by
  simp [phyOK]; omega

/-- THEOREM 702.150a on the cast: the spell enters with two fewer loyalty counters per symbol paid with life -/
theorem phyG_loy (p pl n : Nat) (g : Game) (hn : 0 < n) : compLoy p (phyG pl n g) g.fresh = p - 2 * n := by
  unfold phyG; split
  · omega
  · exact compLoy_mark p _ n _

/-! ## Entry side (R46, GAPS 354): the resolve path (finishSpell) reads Game.phyl -/

/-- the hub's row lookup is the leaf's phyPaid -/
theorem phyPaid_row (g : Game) (sp : Nat) : phyPaid g sp = ((phyRow g sp).map (·.2)).getD 0 := rfl

/-- THEOREM 702.150a: a resolving permanent spell i enters (new id g.fresh) with its printed loyalty
minus 2 per Phyrexian symbol paid with life (compLoy, never below 0) -/
theorem enter_compLoy (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO)
    (hf : findStack g i = some o) (hp : perm o.p.name = true) (hm : impN g i o.p.name = 0) :
    ∃ x ∈ (finishSpell perm g i).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧
      x.p.loyalty = compLoy (o.p.loyP.getD o.p.loyalty) g i := by
  unfold finishSpell; rw [hf]; simp only [hp, if_true, moveTo, outGO, impEnt_default _ _ _ _ hm]
  unfold phyEnt compLoy; rw [phyPaid_row]
  cases h : phyRow g i with
  | none => exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, by simp⟩
  | some e =>
    refine ⟨_, List.mem_map_of_mem (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
    simp

/-- no life paid (no phyl row): printed loyalty -/
theorem enter_nolife (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO)
    (hf : findStack g i = some o) (hp : perm o.p.name = true) (hn : phyRow g i = none) (hm : impN g i o.p.name = 0) :
    ∃ x ∈ (finishSpell perm g i).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧
      x.p.loyalty = o.p.loyP.getD o.p.loyalty := by
  obtain ⟨x, hx, h1, h2, h3⟩ := enter_compLoy perm g i o hf hp hm
  refine ⟨x, hx, h1, h2, ?_⟩; rw [h3]; simp [compLoy, phyPaid_row, hn]

/-- n symbols paid with life (row (i, n) marked last): two fewer per symbol -/
theorem enter_life (perm : Nat → Bool) (g : Game) (i n : Nat) (o : GO)
    (hf : findStack (phyMark i n g) i = some o) (hp : perm o.p.name = true) (hm : impN (phyMark i n g) i o.p.name = 0) :
    ∃ x ∈ (finishSpell perm (phyMark i n g) i).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧
      x.p.loyalty = o.p.loyP.getD o.p.loyalty - 2 * n := by
  obtain ⟨x, hx, h1, h2, h3⟩ := enter_compLoy perm _ i o hf hp hm
  exact ⟨x, hx, h1, h2, by rw [h3, compLoy_mark]⟩

/-- unrelated permanents: phyEnt leaves every object without the new id untouched -/
theorem phyEnt_other (g0 : Game) (i : Nat) (g : Game) (x : GO) (hx : x ∈ g.objs) (hid : x.p.id ≠ g0.fresh) :
    x ∈ (phyEnt g0 i g).objs := by
  unfold phyEnt; split
  · exact hx
  · exact List.mem_map.2 ⟨x, hx, by simp [hid]⟩

end CR.Gm

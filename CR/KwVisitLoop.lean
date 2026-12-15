import CR.RandomLoop
import CR.KwMobDelay
import CR.KwAltLoop
import CR.KwAddLoop
import CR.KwPlotForetell
/-!
# 702.159 visit (701.52 roll to visit), 702.185 warp, 702.162 More Than Meets the Eye on the loop (R29)

* 701.52a/702.159a: rolling to visit = one six-sided roll through the loop's random input
  (RandomLoop.roll: Game.dieO, the counter advances); the Attractions visited are exactly those the
  roller controls with that number lit up (`visited`): visit_run (the roll reads the next input),
  visited_iff, visited_none (no Attraction with that number lit: none visited). The lit numbers and
  the Attractions' visit effects are card data (`lit`). 702.159b "claim the prize" is part of the
  visit effect text: no separate statement.
  The visit ability TRIGGERS (it goes on the stack): the loop has no "visited" event; here the
  visited Attractions' effects are run in order (`visitE`), which is what their triggers do once
  they resolve with nothing in between: GAPS 339.
* 702.185a warp: the cost part is an alternative cost (KwAltLoop.altR); the delayed "exile the
  permanent at the beginning of the next end step" is made like mobilize's (CR/KwMobDelay): one
  EffI.delay, once, end-step pattern, referring to the permanent (603.7c): warpDelay, warp_dt.
  "If the warp cost was paid" needs effMX to know the alternative cost: GAPS 336 (1). 702.185b/c
  "warped" refer to the delayed ability's exile / to the cast: no separate statement beyond warp_dt.
* 702.162a More Than Meets the Eye: the cost part is an alternative cost (altR: mtm_cost); "cast
  converted" (enters transformed, 712.14) is GAPS 331.
-/
namespace CR.KwVisitLoop
open CR CR.Gm CR.GameValid CR.RandomLoop CR.KwAddLoop CR.KwMobDelay CR.KwAltLoop

/-- the Attractions pl controls (layer 2) with result r lit up; lit = card data per object -/
def visited (lit : GO → List Nat) (g : Game) (pl r : Nat) : List GO :=
  g.objs.filter fun o => onBf o && ctlLive g o == pl && (lit o).contains r

/-- 701.52a + 702.159a: roll to visit, then the visited Attractions' visit effects -/
def visitE (lit : GO → List Nat) (eff : GO → EffI) (pl : Nat) (g0 : Game) : EffI :=
  roll 6 (fun r => seqAll ((visited lit g0 pl r).map eff))

/-- THEOREM (701.52a): the roll is the next six-sided input of the game -/
theorem visit_run (lit : GO → List Nat) (eff : GO → EffI) (pl : Nat) (g0 g : Game) :
    (visitE lit eff pl g0).run g = (seqAll ((visited lit g0 pl (g.dieO g.nRand 6)).map eff)).run (bump g) := rfl

/-- THEOREM (701.52a): visited = on the battlefield, controlled by the roller, result lit up -/
theorem visited_iff (lit : GO → List Nat) (g : Game) (pl r : Nat) (o : GO) :
    o ∈ visited lit g pl r ↔ o ∈ g.objs ∧ onBf o = true ∧ ctlLive g o = pl ∧ r ∈ lit o := by
  simp [visited, and_assoc]

/-- no Attraction with that number lit: nothing is visited -/
theorem visited_none (lit : GO → List Nat) (g : Game) (pl r : Nat) (h : ∀ o ∈ g.objs, r ∉ lit o) :
    visited lit g pl r = [] := by
  unfold visited; rw [List.filter_eq_nil_iff]; intro o ho; simp [h o ho]

/-! ## 702.185 warp -/

/-- 702.185a: "exile the permanent this spell becomes at the beginning of the next end step"
(source src's k-th triggered ability, controlled by ctl; t = the permanent) -/
def warpDelay (src ctl k t : Nat) : EffI := .delay src ctl k ⟨.once, some (t, .battlefield)⟩ endPat

/-- THEOREM (702.185a, 603.7a-c): one delayed trigger: once, next end step, referring to t on the
battlefield -/
theorem warp_dt (src ctl k t : Nat) (g : Game) :
    ∃ d, ((warpDelay src ctl k t).run g).dnew = g.dnew ++ [d] ∧ d.dur = .once ∧ d.pat = endPat ∧
      d.ref = some (t, .battlefield) ∧ d.ctrl = ctl ∧ d.src = src :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- the board is untouched when the delayed trigger is made -/
theorem warp_objs (src ctl k t : Nat) (g : Game) : ((warpDelay src ctl k t).run g).objs = g.objs := rfl

def warpedExileTag : Nat := 167

/-- A card is warped in exile only if the delayed warp effect put
that particular incarnation there. -/
def warpedInExile (g : Game) (id : Nat) : Bool :=
  (g.ext warpedExileTag).contains [(id : Int)] &&
    (objById g id).any (fun o => o.zone == .exile)

def recordWarpExile (target new start : Nat) (manaCost : Cost) (g : Game) : Game :=
  if (g.evs.drop start).contains (.zone target new .battlefield .exile) then
    let granted := KwPlotForetell.grantR new manaCost true false g
    { granted with ext := fun tag =>
      if tag = warpedExileTag then [(new : Int)] :: g.ext tag else granted.ext tag }
  else g

theorem recordWarpExile_book (target new start : Nat) (manaCost : Cost) :
    BookOnly (recordWarpExile target new start manaCost) := by
  intro g
  unfold recordWarpExile
  split
  · exact KwPlotForetell.grantR_book new manaCost true false g
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- The effect of the delayed warp ability. A replacement that sends the
permanent somewhere else does not give that resulting object a permission. -/
def warpExile (target : Nat) (manaCost : Cost) : EffI :=
  .look (·.evs.length) fun start =>
    .bind (.leave target .exile) fun new =>
      .book (recordWarpExile target new start manaCost) (recordWarpExile_book target new start manaCost)

theorem warped_exile_recorded (g : Game) (target new start : Nat) (manaCost : Cost) (o : GO)
    (moved : Event.zone target new .battlefield .exile ∈ g.evs.drop start)
    (found : objById g new = some o) (exiled : o.zone = .exile) :
    warpedInExile (recordWarpExile target new start manaCost g) new = true := by
  have happened : (g.evs.drop start).contains (.zone target new .battlefield .exile) = true :=
    List.contains_iff_mem.mpr moved
  have stillThere : objById (recordWarpExile target new start manaCost g) new = some o := by
    simp only [recordWarpExile, happened, ite_true]
    change objById (KwPlotForetell.grantR new manaCost true false g) new = some o
    unfold KwPlotForetell.grantR
    split <;> exact found
  have marked : ((recordWarpExile target new start manaCost g).ext warpedExileTag).contains [(new : Int)] = true := by
    unfold recordWarpExile
    rw [if_pos happened]
    simp
  rw [warpedInExile, marked, stillThere]
  simp [exiled]

theorem no_warp_record_without_exile (g : Game) (target new start : Nat) (manaCost : Cost)
    (missing : Event.zone target new .battlefield .exile ∉ g.evs.drop start) :
    recordWarpExile target new start manaCost g = g := by
  simp [recordWarpExile, missing]

/-- 702.162a / 702.185a cost part: paying the alternative cost is the total cost (no additional costs) -/
theorem mtm_cost (R : Rules) (nm : Nat) (c : Cost) :
    GameValidAll.costA (altR R nm c) nm (some (R.alts nm).length) [] nm = c := alt_cost R nm c

end CR.KwVisitLoop

import CR.Airbend
/-!
# 702.170 plot and 702.143 foretell: restricted lasting cast permissions on the loop (R31, GAPS 340 (4))

R31 hub: a lasting permission (Game.lcast, CR/Airbend) may carry restrictions (Game.lcastT: turn
tag, "on a later turn", "sorcery timing"). GameCast.findLast uses a permission only when `laterOK`
(a cleanup, 514.2, has happened since it was given), and the loop's castC gives the spell sorcery
timing for this cast when the permission says so (`sorcL`, 307.1/702.170d).
* plotE: 702.170c an effect makes card t in exile plotted: its owner may cast it without paying its
  mana cost ({0}, 118.9) on a later turn at sorcery timing (702.170d)
* foretellE: 702.143d an effect makes card t in exile foretold with foretell cost k: castable for k
  after the current turn has ended (702.143a), any timing the card allows
* plot_not_now: 702.170d not during the turn it became plotted (findLast finds nothing)
* plot_later: on a later turn the permission finds it (while it remains in exile)
* plot_sorc: the cast is at sorcery timing whatever the card's type (sorcL)
* foretell_not_now / foretell_later: the same "after the current turn has ended" for foretell
* free_cost: a plotted card costs nothing but the additional costs chosen
Still open: the plot / foretell SPECIAL ACTIONS from hand (702.170a/b, 702.143a/b: no FIn special
action exiling a hand card while paying a cost; GAPS 340 (4)).
-/
namespace CR.KwPlotForetell
open CR CR.Gm CR.GameValid CR.GameValidAll CR.Airbend

/-- {0}: "without paying its mana cost" (118.9) -/
def zero : Cost := { colored := {}, generic := 0 }

/-- grant a restricted lasting permission on exiled card t to its owner -/
def grantR (t : Nat) (k : Cost) (later sorc : Bool) (g : Game) : Game :=
  match g.objs.find? (fun o => o.p.id == t && o.zone == .exile) with
  | some o => { g with lcast := (o.owner, t, k) :: g.lcast, lcastT := (t, g.cleanups, later, sorc) :: g.lcastT }
  | none => g

theorem grantR_book (t k later sorc) : BookOnly (grantR t k later sorc) := by
  intro g; unfold grantR; split
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 702.170c: card t in exile becomes plotted -/
def plotE (t : Nat) : EffI := .book (grantR t zero true true) (grantR_book t zero true true)

/-- 702.143d: card t in exile becomes foretold with foretell cost k -/
def foretellE (t : Nat) (k : Cost) : EffI := .book (grantR t k true false) (grantR_book t k true false)

theorem grantR_restr (t k later sorc) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .exile) = some o) :
    lastRestr (grantR t k later sorc g) t = some (t, g.cleanups, later, sorc) ∧
    (o.owner, t, k) ∈ (grantR t k later sorc g).lcast := by
  simp [grantR, hf, lastRestr]

/-- THEOREM (702.170d / 702.143a "after the current turn has ended"): in the same turn (no cleanup
since) the permission finds nothing -/
theorem not_now (t k sorc) (g : Game) (pl : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .exile) = some o)
    (adventure : adventureFor g pl t = false) (prepared : preparedFor g pl t = false) :
    findLast (grantR t k true sorc g) pl t = none := by
  have h := (grantR_restr t k true sorc g o hf).1
  have : laterOK (grantR t k true sorc g) t = false := by
    have hc : (grantR t k true sorc g).cleanups = g.cleanups := by unfold grantR; rw [hf]
    unfold laterOK; rw [h, hc]; simp
  have noAdventure : adventureFor (grantR t k true sorc g) pl t = false := by
    simpa [grantR, hf, adventureFor] using adventure
  have noPrepared : preparedFor (grantR t k true sorc g) pl t = false := by
    simpa [grantR, hf, preparedFor] using prepared
  simp [findLast, this, noAdventure, noPrepared]

/-- THEOREM (702.170d, 702.143a): on a later turn (a cleanup since) the owner's permission finds it
while it remains in exile -/
theorem later_found (g : Game) (pl t c : Nat) (k : Cost) (o : GO) (sorc : Bool)
    (hl : (pl, t, k) ∈ g.lcast) (hr : lastRestr g t = some (t, c, true, sorc)) (hc : c < g.cleanups)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .exile) = some o) : findLast g pl t = some o := by
  have : laterOK g t = true := by simp [laterOK, hr, hc]
  exact findLast_found g pl t k o hl this hf

/-- THEOREM (702.170d "during their main phase while the stack is empty"): the cast is at sorcery
timing whatever the card's own timing -/
theorem plot_sorc (g : Game) (pl t nm : Nat) (base : Nat → Bool) (hl : lastFor g pl t = true)
    (hs : lastSorc g t = true) : sorcL g pl t nm base nm = true := by
  simp [sorcL, hl, hs]

/-- without a sorcery-timing restriction the card's own timing stays -/
theorem sorcL_plain (g : Game) (pl t nm n : Nat) (base : Nat → Bool) (hs : lastSorc g t = false) :
    sorcL g pl t nm base n = base n := by
  simp [sorcL, hs]

/-- THEOREM (702.170d, 118.9): a plotted card costs only the additional costs chosen -/
theorem free_cost (R : Rules) (g : Game) (pl i nm : Nat) (base : Nat → Cost) (h : lcOf g pl i = some zero) :
    costLast R g pl i nm false [] base nm = zero := by
  simp [costLast, h]

end CR.KwPlotForetell

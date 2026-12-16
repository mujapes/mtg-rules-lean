import CR.SettledBoard
import CR.FaceStep
/-!
# W1 K16: 704.5v (Siege at defense 0) on the settled board

Re-credit (W1): the ledger credited 704.5v to BattleSBA.nonsiege_zero_defense, whose content is the
non-Siege rule 704.5w. 704.5v is the Siege rule: when the state-based actions are done, no Siege with
defense 0 that is not the source of a triggered ability still waiting (Perm.chapterPending) is on the
battlefield. The pending-source exception is BattleSBA.siege_pending_stays. Quantified over every game.
-/
namespace CR.CovW1_K16
open CR CR.Gm CR.SettledBoard CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (704.5v): on a board where no state-based action applies, every Siege with defense 0 is the
source of an ability that has triggered but not yet left the stack -/
theorem siege_zero_gone (g : Game) (h : Gm.applies g = false) (o : SB.Perm) (ho : o ∈ (bfView g).bf)
    (hs : o.siege = true) (hc : o.chapterPending = false) : o.defense ≠ 0 := by
  intro hd
  have hx : SB.dies (bfView g) o = true := by simp [SB.dies, hd, hs, hc]
  rw [nodies g h o ho] at hx; cases hx

/-- 310.12b: after the Siege's triggered ability resolves, only
the resulting exiled object can receive the free transformed cast. -/
def siegeDefeat (battle controller : Nat) : EffI :=
  .bind (.leave battle .exile) (offerFreeTransformed controller)

private def siegeDefeatGame : Game :=
  let front : SB.Perm :=
    { id := 0, ctrl := 0, name := 10, tough := 0, damage := 0, dt := false,
      legend := false, siege := true, ctype := 2 ^ SB.CT.battle }
  let back : SB.Perm :=
    { front with
      name := 11, siege := false, creatureOrBattle := true, power := 2, tough := 3,
      ctype := 2 ^ SB.CT.creature }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .battlefield, p := front, nrm := some front, alt := [back], lay := Lay.tdfc }]
    pls := [player, player], fresh := 1 }

theorem siege_defeat_offers_exiled_back_face :
    let game := (siegeDefeat 0 0).run siegeDefeatGame
    (objById game 1).any (fun o => o.zone == .exile && o.p.name == 10) = true ∧
      freeTransformedFor game 0 1 = true := by
  decide

private def siegeDefeatRules : Rules :=
  { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
    cost := fun _ => ⟨{}, 3, 0, {}⟩, sorc := fun _ => true,
    ab := fun _ => [], mab := fun _ => [], main := true }

private def siegeDefeatCast : FC :=
  let game := (siegeDefeat 0 0).run siegeDefeatGame
  let priority : PS := { s := { g := game }, active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [{}, {}] } } }
  fcstepF siegeDefeatRules (fun _ => none) (fun _ => none)
    (fun _ => .battlefield) (fun _ => []) (fun _ _ => true) {} false start (.castC 1 0 0 [])

#guard
  let g := siegeDefeatCast.cc.c.ps.s.g
  (objById g 2).any (fun o => o.zone == .stack && o.p.name == 11) &&
    EnterTF.marked g 2 && !freeTransformedFor g 0 1

#guard
  let advance (s : FC) := fcstepF siegeDefeatRules (fun _ => none) (fun _ => none)
    (fun _ => .battlefield) (fun _ => []) (fun _ _ => true) {} false s (.m .pass)
  let g := (advance (advance siegeDefeatCast)).cc.c.ps.s.g
  (objById g 3).any (fun o => o.zone == .battlefield && o.p.name == 11) &&
    g.tback.contains (3, 1)

end CR.CovW1_K16

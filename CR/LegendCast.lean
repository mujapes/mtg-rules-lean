import CR.GameValidAllP5
/-!
# 205.4e: the legendary instant/sorcery casting restriction, on both cast paths of the loop (R21)

R21 hub edit: `legCastBad c pl i` (GameValidP3) = the object pl would cast is a legendary instant
or sorcery (Perm.legend and the instant/sorcery card type, `nonperm`) and pl controls no legendary
creature or legendary planeswalker on the battlefield (phased-out permanents don't count, 702.26b).
`Move.apply (.cast ..)` refuses it next to 305.9, and the castC announcement check refuses it as
its announcement check. The cast commits its bookkeeping only after the core move pushes a spell.
-/
namespace CR.LegendCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- pl controls a legendary creature or planeswalker that is not phased out -/
def hasLegend (g : Game) (pl : Nat) : Bool :=
  g.objs.any fun x => onBf x && !(g.out.any (·.1 == x.p.id)) && x.p.ctrl == pl && x.p.isLegendary && (x.p.isCreature || x.p.pw)

theorem legCastBad_iff (c : CS) (pl i : Nat) :
    legCastBad c pl i = true ↔
      (∃ o, findCast c.ps.s.g pl i = some o ∧ o.p.legend = true ∧ o.p.nonperm = true) ∧ hasLegend c.ps.s.g pl = false := by
  unfold legCastBad hasLegend
  cases findCast c.ps.s.g pl i <;> simp

/-- 205.4e: a nonlegendary spell, or any permanent spell, is never restricted -/
theorem not_bad_of (c : CS) (pl i : Nat)
    (h : ∀ o, findCast c.ps.s.g pl i = some o → o.p.legend = false ∨ o.p.nonperm = false) :
    legCastBad c pl i = false := by
  cases hb : legCastBad c pl i
  · rfl
  · obtain ⟨⟨o, hf, hl, hn⟩, _⟩ := (legCastBad_iff c pl i).1 hb
    rcases h o hf with e | e <;> simp_all

/-- 205.4e: controlling a legendary creature or planeswalker lifts the restriction -/
theorem not_bad_with_legend (c : CS) (pl i : Nat) (h : hasLegend c.ps.s.g pl = true) :
    legCastBad c pl i = false := by
  cases hb : legCastBad c pl i
  · rfl
  · rw [((legCastBad_iff c pl i).1 hb).2] at h; cases h

/-- 205.4e: the core cast move on a restricted legendary instant/sorcery changes nothing -/
theorem cast_refused (R : Rules) (c : CS) (pl i : Nat) (h : legCastBad c pl i = true) :
    (Move.cast pl i).apply R c = c := by
  rw [Move.apply_cast, if_pos (by rw [h, Bool.or_true])]

/-- 205.4e in the loop: announcing a restricted legendary instant/sorcery changes nothing -/
theorem castC_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hb : legCastBad s.cc.c (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf,
    gyP_of_found (ckR R o) _ _ _ o hf]
  have unchanged : setGame s.cc.c.ps.s.g s.cc.c = s.cc.c := by cases s.cc.c; rfl
  simp only [unchanged, hb, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- A graveyard cast checks the legendary restriction on the state
that includes the graveyard permission. -/
theorem castC_grave_refused (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat)
    (tg : List Tgt) alt adds dv fd (o : GO) (hd : s.cc.c.ps.stepDone = false)
    (found : let g := s.cc.c.ps.s.g
      let pl := castPl g s.cc.c.ps.holder i
      findCast (gyP R g pl i) pl i = some o)
    (blocked : let g := s.cc.c.ps.s.g
      let pl := castPl g s.cc.c.ps.holder i
      legCastBad (setGame (gyP (ckR R o) g pl i) s.cc.c) pl i = true) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  dsimp only at found blocked
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, found, blocked,
    Bool.not_true, Bool.and_false, Bool.false_and]

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 1, 0, {}⟩, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [],
      main := true, gyc := fun n => if n == 5 then some (some 0, true) else none,
      alts := fun _ => [⟨{}, 1, 0, {}⟩], isLand := (· == 6) }
  let spell : SB.Perm :=
    { id := 1, ctrl := 0, name := 5, tough := 0, damage := 0, dt := false, legend := true,
      ctype := 1 <<< SB.CT.sorcery }
  let legend : SB.Perm :=
    { spell with id := 2, name := 7, tough := 2, creatureOrBattle := true, ctype := 1 <<< SB.CT.creature }
  let land : SB.Perm := { spell with name := 6, ctype := 1 <<< SB.CT.land, legend := false }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let run (objects : List GO) (alt : Option Nat) :=
    let g : Game := { objs := objects, pls := [player, player], fresh := 3 }
    let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := g }, active := 0, holder := 0, passes := 0 }, pools := [{ c := 1 }, {}] } } }
    fcstep rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false start (.castC 1 0 0 [] alt)
  let refused := run [{ zone := .graveyard, p := spell }] (some 0)
  let allowed := run [{ zone := .graveyard, p := spell }, { zone := .battlefield, p := legend }] (some 0)
  let landCast := run [{ zone := .hand, p := land }] none
  refused.cc.c.ps.s.stack.isEmpty && refused.cc.c.ps.s.g.fresh == 3 &&
    refused.casts == 0 && refused.chs.isEmpty && refused.kicks.isEmpty && refused.dvs.isEmpty &&
    (refused.cc.c.pools.head?).any (·.c == 1) && (refused.cc.c.ps.s.g.ext 11).isEmpty &&
    allowed.cc.c.ps.s.stack == [(3, 0)] && allowed.casts == 1 &&
    landCast.cc.c.ps.s.stack.isEmpty && landCast.cc.c.ps.s.g.fresh == 3 &&
    landCast.casts == 0 && landCast.chs.isEmpty && (landCast.cc.c.pools.head?).any (·.c == 1)

end CR.LegendCast

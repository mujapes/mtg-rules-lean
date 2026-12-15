import CR.GameValidP3
import CR.ReplGame
import CR.Dig
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R109: keyword actions that move one card on the effect language (EffI.run)

`firstTo_split`: the first object of the list satisfying the selection is the one moved, in place,
as a new object (400.7) in the new zone, with one zone event. On EffI.run:
* 701.17a mill: `.first (isZ .library pl) .graveyard` moves pl's TOP library card (the first library
  object of pl, the zone order of GameCards/LibOrder) to the graveyard; `millE n` = n times.
* 701.13a exile: `.move t .exile` moves card t from whatever zone it is in (stack excepted:
  400.4a on this machine, see GAPS) to exile.
-/
namespace CR.KwR109c
open CR CR.Gm CR.GameValid

theorem firstTo_split (q : GO → Bool) (z : Zone) (f : Nat) (o : GO) (post : List GO) :
    ∀ (pre : List GO), (∀ x ∈ pre, q x = false) → q o = true →
    firstTo q z f (pre ++ o :: post) =
      some (pre ++ { o with zone := z, p := ({ o.p with id := f, ctrl := zctl o z, ts := f }).reborn } :: post, .zone o.p.id f o.zone z)
  | [], _, ho => by simp [firstTo, ho]
  | x :: pre, h, ho => by
    have ih := firstTo_split q z f o post pre (fun y hy => h y (by simp [hy])) ho
    simp [firstTo, h x (by simp), ih]

theorem moveFirst_split (q : GO → Bool) (z : Zone) (g : Game) (o : GO) (pre post : List GO)
    (hs : g.objs = pre ++ o :: post) (hpre : ∀ x ∈ pre, q x = false) (ho : q o = true) :
    moveFirst q z g = finishFirstMove g z (pre ++ ({ o with zone := z, p := ({ o.p with id := g.fresh, ctrl := zctl o z, ts := g.fresh }).reborn } :: post), .zone o.p.id g.fresh o.zone z) := by
  unfold moveFirst; rw [hs, firstTo_split q z g.fresh o post pre hpre ho]

/-- THEOREM (701.17a, one card): milling moves pl's top library card (the first library object of
pl) into the graveyard as a new object, the rest of the game's objects in place, with its zone event -/
theorem mill_top (g : Game) (pl : Nat) (o : GO) (pre post : List GO) (hs : g.objs = pre ++ o :: post)
    (hpre : ∀ x ∈ pre, isZ .library pl x = false) (ho : isZ .library pl o = true) :
    (EffI.first (isZ .library pl) .graveyard).run g = finishFirstMove g .graveyard
      (pre ++ ({ o with zone := .graveyard, p := ({ o.p with id := g.fresh, ctrl := zctl o .graveyard, ts := g.fresh }).reborn } :: post),
        .zone o.p.id g.fresh .library .graveyard) := by
  have hz : o.zone = .library := by simp [isZ] at ho; exact ho.1
  simp only [EffI.run]
  rw [if_neg (by simp), moveFirst_split _ _ g o pre post hs (fun x hx => by simp [hpre x hx]) (by simp [ho, hz, nbfx, fixd, nbf])]
  rw [StickerClock.renewSelected_hidden_source]
  · simp [entZ, hz]
  · intro x selected
    simp only [Bool.and_eq_true, isZ, beq_iff_eq] at selected
    rw [selected.2.2.1]; rfl

/-- "mill n" as effect-language instructions: n single mills in sequence -/
def millE (pl : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | n + 1 => .seq (.first (isZ .library pl) .graveyard) (millE pl n)

/-- THEOREM (701.17a, n cards): mill n+1 = mill the top card (mill_top), then mill n -/
theorem millE_succ (pl n : Nat) (g : Game) :
    (millE pl (n + 1)).run g = (millE pl n).run ((EffI.first (isZ .library pl) .graveyard).run g) := rfl

private def queueStackExile (id : Nat) : EffI :=
  .book (fun g => { g with sxo := g.sxo ++ [(id, none)] })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def exileZone (g : Game) (id : Nat) : Nat :=
  if g.out.any (·.1 == id) then 9
  else ((objById g id).map fun o => ReplGame.zc o.zone).getD 9

/-- 701.13a: choose the normal departure path for the object's current zone.
A stack entry is removed by the same resolution hook as other stack exiles. -/
def exileObject (id : Nat) : EffI :=
  .look (fun g => exileZone g id) fun
    | 2 => .leave id .exile
    | 4 => queueStackExile id
    | 7 | 8 | 9 => .prims 0 []
    | _ => .move id .exile

theorem exileObject_battlefield (g : Game) (id : Nat) (o : GO)
    (found : objById g id = some o) (zone : o.zone = .battlefield) (active : g.out.any (·.1 == id) = false) :
    (exileObject id).run g = (EffI.leave id .exile).run g := by
  have key : exileZone g id = 2 := by
    simp only [exileZone, active, Bool.false_eq_true, ite_false, found, Option.map_some,
      Option.getD_some, zone, ReplGame.zc]
  simp only [exileObject, EffI.run, key]

theorem exileObject_stack (g : Game) (id : Nat) (o : GO)
    (found : objById g id = some o) (zone : o.zone = .stack) (active : g.out.any (·.1 == id) = false) :
    ((exileObject id).run g).sxo = g.sxo ++ [(id, none)] := by
  have key : exileZone g id = 4 := by
    simp only [exileZone, active, Bool.false_eq_true, ite_false, found, Option.map_some,
      Option.getD_some, zone, ReplGame.zc]
  simp only [exileObject, queueStackExile, EffI.run, key]

/-- THEOREM (701.13a): exiling card t moves it to exile from the zone it is in (not the stack) as a
new object with a zone event from that zone -/
theorem exile_from_anywhere (g : Game) (t : Nat) (o : GO) (pre post : List GO) (hs : g.objs = pre ++ o :: post)
    (hpre : ∀ x ∈ pre, x.p.id = t → x.zone = .stack) (ho : o.p.id = t) (hz : o.zone ≠ .stack) (hf : fixd o = false) :
    (EffI.move t .exile).run g = StickerClock.renewMoved g
      { g with objs := pre ++ ({ o with zone := .exile, p := ({ o.p with id := g.fresh, ctrl := zctl o .exile, ts := g.fresh }).reborn } :: post),
               fresh := g.fresh + 1, evs := g.evs ++ [.zone t g.fresh o.zone .exile] } := by
  simp only [EffI.run, canMoveCardIn_other g .exile _ (by decide), canMoveCard_other .exile _ (by decide)]
  rw [if_neg (by simp), moveFirst_split _ _ g o pre post hs
    (fun x hx => by
      by_cases h : x.p.id = t
      · simp [hpre x hx h]
      · simp [h]) (by simp [ho, hz, nbfx, hf, nbf])]
  simp [entZ, ho, finishFirstMove]

/-- THEOREM (701.17c, 610.3): an instruction referring to the milled card ("bind": the rest k gets the
new object's id) finds it: k runs with the id of the milled card, which is in the graveyard -/
theorem milled_found (g : Game) (pl : Nat) (o : GO) (pre post : List GO) (hs : g.objs = pre ++ o :: post)
    (hpre : ∀ x ∈ pre, isZ .library pl x = false) (ho : isZ .library pl o = true) (k : Nat → EffI) :
    (EffI.bind (.first (isZ .library pl) .graveyard) k).run g = (k g.fresh).run ((EffI.first (isZ .library pl) .graveyard).run g) ∧
    ∃ y ∈ ((EffI.first (isZ .library pl) .graveyard).run g).objs, y.p.id = g.fresh ∧ y.zone = .graveyard ∧ y.owner = o.owner := by
  refine ⟨rfl, ?_⟩
  rw [mill_top g pl o pre post hs hpre ho]
  exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), by simp [SB.Perm.reborn], rfl, rfl⟩
/-! ## References to the cards actually milled -/

def millSelection (g : Game) (player count : Nat) : List Nat :=
  ((g.objs.filter (isZ .library player)).take count).map (·.p.id)

private def moveMilled (player : Nat) (ids : List Nat) : EffI :=
  ids.foldr (fun id next =>
    .seq (.first (fun o => isZ .library player o && o.p.id == id) .graveyard) next) (.prims 0 [])

private def visibleMilled (sources : List Nat) (cursor : Nat) (g : Game) : List Nat :=
  ((g.evs.drop cursor).filterMap fun
    | .zone old new .library destination =>
      if sources.contains old && publicZ destination && !downNow g new &&
        (objById g new).any (fun o => o.zone == destination) then some new else none
    | _ => none).eraseDups

/-- The caller supplies the count after any count-changing mill replacement.
Freeze the affected top cards before attempting any of the individual moves.
The continuation receives every still-visible successor from those moves. -/
def millWithResult (player : Nat) (count : Game → Nat) (use : List Nat → EffI) : EffI :=
  ReplGame.lookL (fun g => millSelection g player (count g)) fun sources =>
    .look (·.evs.length) fun cursor =>
      .seq (moveMilled player sources) (ReplGame.lookL (visibleMilled sources cursor) use)

def milledValue (g : Game) (ids : List Nat) (value : GO → Nat) : Nat :=
  (ids.filterMap fun id => (objById g id).map value).sum

def forMilled (ids : List Nat) (action : Nat → EffI) : EffI :=
  ids.foldr (fun id next => .seq (action id) next) (.prims 0 [])

def allowMilledCast (player : Nat) (ids : List Nat) : EffI :=
  forMilled ids (fun id => Dig.grantTo player id none)

def chooseMilled (player key : Nat) (ids : List Nat) (action : Nat → EffI) : EffI :=
  match ids with
  | [] => .prims 0 []
  | first :: _ =>
    .look (fun g =>
      let preferred := g.picks (player, key)
      if ids.contains preferred then preferred else first) action

theorem millWithResult_reads_moves (player : Nat) (count : Game → Nat) (use : List Nat → EffI)
    (g : Game) :
    let sources := millSelection g player (count g)
    let moved := (moveMilled player sources).run g
    (millWithResult player count use).run g =
      (use (visibleMilled sources g.evs.length moved)).run moved := by
  unfold millWithResult
  rw [ReplGame.lookL_run]
  simp only [EffI.run]
  rw [ReplGame.lookL_run]

end CR.KwR109c

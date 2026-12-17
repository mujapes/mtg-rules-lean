import CR.GameValidAllP6
import CR.ExtStore
/-!
# W2 K38: changing the targets of a spell (115.7) through the loop's target reader

W2 hub pass (GameValidAllP4.tgtC): a spell resolves with the targets chosen when it was cast (FC.chs), as
changed since by effects: an ext 52 row [spell id, position, kind, id] replaces the target at that
position (the latest row wins), and nothing else of the spell's choices (mode, X, division, FC.chs /
FC.dvs) is touched. An effect that changes targets is a generic bookkeeping effect writing such rows
(`chgE`): it checks each new target with the loop's own target rule (legalG, 115.7a) and the final set
with the card's grouping rule (115.7e). Quantified over every loop state, spell and change.
-/
namespace CR.CovW2_K38
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- the ext 52 row that sets position j of spell sp to target t -/
def tgtRow (sp j : Nat) : Tgt → List Int
  | .pl n => [Int.ofNat sp, Int.ofNat j, 0, Int.ofNat n]
  | .obj n => [Int.ofNat sp, Int.ofNat j, 1, Int.ofNat n]

theorem tgtRow_take (sp j : Nat) (t : Tgt) : (tgtRow sp j t).take 2 = [Int.ofNat sp, Int.ofNat j] := by
  cases t <;> rfl

/-- the overlay read at one position after a row for it was added: the new target -/
theorem retgtAt_new (rows : List (List Int)) (sp j : Nat) (t t0 : Tgt) :
    retgtAt (rows ++ [tgtRow sp j t]) sp j t0 = t := by
  unfold retgtAt
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  simp only [tgtRow_take, beq_self_eq_true, ite_true, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  cases t <;> simp [tgtRow]

/-- ... and at any other position (or other spell) the old reading -/
theorem retgtAt_other (rows : List (List Int)) (sp j sp' j' : Nat) (t t0 : Tgt) (h : (sp', j') ≠ (sp, j)) :
    retgtAt (rows ++ [tgtRow sp j t]) sp' j' t0 = retgtAt rows sp' j' t0 := by
  unfold retgtAt
  have hne : ((tgtRow sp j t).take 2 == [Int.ofNat sp', Int.ofNat j']) = false := by
    rw [tgtRow_take]; simp only [beq_eq_false_iff_ne, ne_eq, List.cons.injEq, Int.ofNat.injEq, and_true]
    intro ⟨a, b⟩; exact h (by rw [a, b])
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  simp only [hne, Bool.false_eq_true, ite_false, List.append_nil]

/-- the overlay keeps the number and order of the targets: position n reads the chosen target at n
through the rows -/
theorem retgtL_get (rows : List (List Int)) (sp : Nat) : ∀ (j0 : Nat) (ts : List Tgt) (n : Nat),
    (retgtL rows sp j0 ts)[n]? = (ts[n]?).map (retgtAt rows sp (j0 + n))
  | _, [], _ => rfl
  | j0, t :: ts, 0 => rfl
  | j0, t :: ts, n + 1 => by
    simp only [retgtL, List.getElem?_cons_succ]
    rw [retgtL_get rows sp (j0 + 1) ts n]; congr 2; omega

theorem retgtL_length (rows : List (List Int)) (sp : Nat) : ∀ (j0 : Nat) (ts : List Tgt),
    (retgtL rows sp j0 ts).length = ts.length
  | _, [] => rfl
  | j0, _ :: ts => by simp [retgtL, retgtL_length rows sp (j0 + 1) ts]

/-- the change one effect makes: the new targets (position, target) of spell sp whose source is src;
each is used only if it is a legal target now (the loop's rule legalG, 115.7a), and the whole change
only if the final set passes the card's grouping rule `ok` (115.7e: only the final set is evaluated) -/
def chgRows (legal : Game → Tgt → Bool) (g : Game) (src sp : Nat) (news : List (Nat × Tgt)) : List (List Int) :=
  (news.filter (fun nt => legalG legal g src nt.2)).map (fun nt => tgtRow sp nt.1 nt.2)

def chgB (legal : Game → Tgt → Bool) (ok : Game → List (List Int) → Bool) (src sp : Nat) (news : List (Nat × Tgt)) (g : Game) : Game :=
  if ok g (g.ext 52 ++ chgRows legal g src sp news) then
    { g with ext := fun t => if t = 52 then g.ext 52 ++ chgRows legal g src sp news else g.ext t }
  else g

theorem chgB_book (legal ok) (src sp : Nat) (news) : BookOnly (chgB legal ok src sp news) := by
  intro g; unfold chgB; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 115.7: the target-changing effect (a generic effect: objects untouched, bookkeeping only) -/
def chgE (legal : Game → Tgt → Bool) (ok : Game → List (List Int) → Bool) (src sp : Nat) (news : List (Nat × Tgt)) : EffI :=
  .gen (fun _ o => o) (chgB legal ok src sp news) (fun _ => Ext.kept_id) (chgB_book legal ok src sp news)

/-- the loop's reading of spell sp's targets in a loop state whose game is g -/
theorem tgtC_reads (s : FC) (tgt) (sp : Nat) (c : Nat × Nat × List Tgt) (h : s.chs.lookup sp = some c) :
    tgtC s tgt (sp, 0) = retgtL (s.cc.c.ps.s.g.ext 52) sp 0 c.2.2 := by
  simp [tgtC, h]

/-- SCHEMA (115.7, 608.2b): after a one-target change of position j of spell sp to t, the loop reads t at
position j and the old target everywhere else; the number of targets is the one chosen at the cast -/
theorem change_one (s : FC) (tgt) (sp j : Nat) (t : Tgt) (c : Nat × Nat × List Tgt) (h : s.chs.lookup sp = some c)
    (rows : List (List Int)) (hrow : s.cc.c.ps.s.g.ext 52 = rows ++ [tgtRow sp j t]) :
    (tgtC s tgt (sp, 0)).length = c.2.2.length ∧
    (j < c.2.2.length → (tgtC s tgt (sp, 0))[j]? = some t) ∧
    (∀ n, n ≠ j → (tgtC s tgt (sp, 0))[n]? = (c.2.2[n]?).map (retgtAt rows sp n)) := by
  rw [tgtC_reads s tgt sp c h, hrow]
  refine ⟨retgtL_length _ _ _ _, fun hj => ?_, fun n hn => ?_⟩
  · rw [retgtL_get]; simp only [Nat.zero_add]
    rw [List.getElem?_eq_getElem hj]; simp [retgtAt_new]
  · rw [retgtL_get]; simp only [Nat.zero_add]
    cases c.2.2[n]? with
    | none => rfl
    | some t0 => simp only [Option.map_some]; rw [retgtAt_other rows sp j sp n t t0 (by intro e; cases e; exact hn rfl)]

/-- THEOREM (115.7a, 115.7c, 115.7d): the change effect run on game g adds exactly the rows of the new
targets that are legal now: each target is changed only to a legal target, an illegal new target leaves
the old one (the row is not written), and any number of positions may be named -/
theorem change_legal (legal ok) (src sp : Nat) (news : List (Nat × Tgt)) (g : Game)
    (hok : ok g (g.ext 52 ++ chgRows legal g src sp news) = true) :
    ((chgE legal ok src sp news).run g).ext 52 = g.ext 52 ++ chgRows legal g src sp news ∧
    (∀ r ∈ chgRows legal g src sp news, ∃ j t, r = tgtRow sp j t ∧ (j, t) ∈ news ∧ legalG legal g src t = true) := by
  refine ⟨by rw [chgE, Ext.gen_run]; simp [chgB, hok], ?_⟩
  intro r hr
  simp only [chgRows, List.mem_map, List.mem_filter] at hr
  obtain ⟨⟨j, t⟩, ⟨hm, hl⟩, rfl⟩ := hr
  exact ⟨j, t, rfl, hm, hl⟩

/-- THEOREM (115.7a): a new target that is not legal now changes nothing at its position -/
theorem change_illegal_kept (legal : Game → Tgt → Bool) (src sp : Nat) (j : Nat) (t : Tgt) (g : Game)
    (hl : legalG legal g src t = false) :
    chgRows legal g src sp [(j, t)] = [] := by
  simp [chgRows, hl]

/-- THEOREM (115.7b): "change a target": a one-element change names at most one position -/
theorem change_a_target (legal : Game → Tgt → Bool) (src sp : Nat) (j : Nat) (t : Tgt) (g : Game) :
    (chgRows legal g src sp [(j, t)]).length ≤ 1 := by
  unfold chgRows; simp only [List.filter_cons, List.filter_nil]; split <;> simp

/-- THEOREM (115.7e): only the final set is evaluated: a change whose final set of rows fails the
card's rule is not made at all (every target stays), whatever the individual new targets are -/
theorem change_final_set (legal ok) (src sp : Nat) (news : List (Nat × Tgt)) (g : Game)
    (hok : ok g (g.ext 52 ++ chgRows legal g src sp news) = false) :
    ((chgE legal ok src sp news).run g).ext = g.ext := by
  rw [chgE, Ext.gen_run]; simp [chgB, hok]

/-- THEOREM (115.7f, 115.8, 700.2f): changing targets touches only the target overlay in the game: the
spell's recorded choices (mode and X: FC.chs, division: FC.dvs, additional costs: FC.kicks), from which
the loop builds the resolving effect (effChosen), are not game data, so they are what was chosen at the
cast; and the number of targets (one division part per target, in target order) is unchanged -/
theorem change_keeps_choices (legal ok) (src sp : Nat) (news : List (Nat × Tgt)) (s : FC) (R : Rules) (k : Nat × Nat)
    (tgt) (c : Nat × Nat × List Tgt) (h : s.chs.lookup sp = some c) :
    (let s' : FC := { s with cc := { s.cc with c := setGame ((chgE legal ok src sp news).run s.cc.c.ps.s.g) s.cc.c } }
     effChosen R s'.chs s'.kicks k s'.dvs = effChosen R s.chs s.kicks k s.dvs) ∧
    (tgtC { s with cc := { s.cc with c := setGame ((chgE legal ok src sp news).run s.cc.c.ps.s.g) s.cc.c } } tgt (sp, 0)).length = c.2.2.length := by
  refine ⟨rfl, ?_⟩
  simp [tgtC, h, retgtL_length]

theorem retgtAt_others (rows : List (List Int)) (sp n : Nat) (t0 : Tgt) : ∀ (l : List (Nat × Tgt)),
    (∀ nt ∈ l, nt.1 ≠ n) → retgtAt (rows ++ l.map (fun nt => tgtRow sp nt.1 nt.2)) sp n t0 = retgtAt rows sp n t0
  | [], _ => by simp
  | nt :: l, h => by
    have e : rows ++ (nt :: l).map (fun nt => tgtRow sp nt.1 nt.2) = (rows ++ [tgtRow sp nt.1 nt.2]) ++ l.map (fun nt => tgtRow sp nt.1 nt.2) := by simp
    rw [e, retgtAt_others (rows ++ [tgtRow sp nt.1 nt.2]) sp n t0 l (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact retgtAt_other rows sp nt.1 sp n nt.2 t0 (by intro e; cases e; exact h nt List.mem_cons_self rfl)

/-- THEOREM (115.7d): "choose new targets": every target at a position the player does not change stays
as it is, even if it is illegal now (no legality check is made for it); the new ones written are legal -/
theorem choose_new_keeps (legal : Game → Tgt → Bool) (g : Game) (src sp n : Nat) (news : List (Nat × Tgt)) (t0 : Tgt)
    (hn : ∀ nt ∈ news, nt.1 ≠ n) :
    retgtAt (g.ext 52 ++ chgRows legal g src sp news) sp n t0 = retgtAt (g.ext 52) sp n t0 := by
  unfold chgRows
  exact retgtAt_others _ sp n t0 _ (fun nt h => hn nt (List.mem_filter.mp h).1)

/-- THEOREM (115.8, 700.2f): changing the targets of a modal spell can't change its mode: whatever target
changes the game holds (any ext 52 rows), the loop resolves the spell with the mode, X and additional
costs recorded at its cast, and reads the same number of targets -/
theorem mode_unchanged (s : FC) (R : Rules) (tgt) (sp : Nat) (rows : List (List Int)) (c : Nat × Nat × List Tgt)
    (h : s.chs.lookup sp = some c) :
    let s' : FC := { s with cc := { s.cc with c := setGame { s.cc.c.ps.s.g with ext := fun t => if t = 52 then rows else s.cc.c.ps.s.g.ext t } s.cc.c } }
    effChosen R s'.chs s'.kicks (sp, 0) s'.dvs = effChosen R s.chs s.kicks (sp, 0) s.dvs ∧
    (∀ d, s.dvs.lookup sp = some d → d ≠ [] → effChosen R s'.chs s'.kicks (sp, 0) s'.dvs = R.effDv (sp, 0) c.1 c.2.1 ((s.kicks.lookup sp).getD []) d) ∧
    (tgtC s' tgt (sp, 0)).length = (tgtC s tgt (sp, 0)).length := by
  intro s'
  refine ⟨rfl, fun d hd hne => effChosen_div R s.chs s.kicks s.dvs sp c d h hd hne, ?_⟩
  simp [s', tgtC, h, retgtL_length]

/-- THEOREM (115.9a): "a spell with [N] targets" counts the times an object or player was chosen as a
target when the spell was put on the stack: the number of targets the loop reads is that number,
whatever target changes have been made since, and whether or not they are legal now -/
theorem count_as_chosen (s : FC) (tgt) (sp : Nat) (c : Nat × Nat × List Tgt) (h : s.chs.lookup sp = some c) :
    (tgtC s tgt (sp, 0)).length = c.2.2.length := by
  rw [tgtC_reads s tgt sp c h, retgtL_length]

/-- THEOREM (115.9c): "a spell that targets only [something]" reads the targets as modified by effects
that changed them: position by position, the loop's current targets are the chosen ones overlaid with
the latest change for that position -/
theorem only_as_modified (s : FC) (tgt) (sp : Nat) (c : Nat × Nat × List Tgt) (h : s.chs.lookup sp = some c) (n : Nat) :
    (tgtC s tgt (sp, 0))[n]? = (c.2.2[n]?).map (retgtAt (s.cc.c.ps.s.g.ext 52) sp n) := by
  rw [tgtC_reads s tgt sp c h, retgtL_get]; simp

/-- 115.9b: inspect the current target in its expected zone. Use the
current object or player even if the spell could no longer choose it. -/
def currentTargetMatches (g : Game) (zone : Nat → Zone) (object : GO → Bool) (player : Nat → Bool) :
    Tgt → Bool
  | .obj id => !(g.out.any (·.1 == id)) &&
    (objById g id).any (fun o => o.zone == zone id && object o)
  | .pl seat => liveP g seat && player seat

def entryTargetsMatching (s : FC) (tgt : (Nat × Nat) → List Tgt) (key : Nat × Nat)
    (zone : Nat → Zone) (object : GO → Bool) (player : Nat → Bool) : Bool :=
  let state := s.cc.c.ps.s
  state.stack.contains key &&
    (tgtE state (tgtC s tgt) key).any (currentTargetMatches state.g zone object player)

theorem currentTargetMatches_object (g : Game) (zone : Nat → Zone) (object : GO → Bool)
    (player : Nat → Bool) (id : Nat) :
    currentTargetMatches g zone object player (.obj id) = true ↔
      (g.out.any (·.1 == id)) = false ∧
        ∃ o, objById g id = some o ∧ o.zone = zone id ∧ object o = true := by
  simp [currentTargetMatches, Option.any_eq_true]

theorem entryTargetsMatching_iff (s : FC) (tgt : (Nat × Nat) → List Tgt) (key : Nat × Nat)
    (zone : Nat → Zone) (object : GO → Bool) (player : Nat → Bool) :
    entryTargetsMatching s tgt key zone object player = true ↔
      key ∈ s.cc.c.ps.s.stack ∧
        ∃ target ∈ tgtE s.cc.c.ps.s (tgtC s tgt) key,
          currentTargetMatches s.cc.c.ps.s.g zone object player target = true := by
  simp [entryTargetsMatching, List.any_eq_true]

/-- 700.2g and 707.10: a spell copy resolves with the original
announced mode, X and cost choices, using its own new spell key. -/
theorem copied_spell_choices (s : FC) (R : Rules) (source : Nat) (controller : Option Nat) (o : GO)
    (allowed : stackRestricted s.cc.c.ps.s.g source 1 = false)
    (found : s.cc.c.ps.s.g.objs.find? (fun card => card.p.id == source && card.zone == .stack) = some o)
    (ordinary : ∀ mode, fusedResolutionModes (copyWG s.cc.c.ps.s source controller).g
      (s.cc.c.ps.s.g.fresh, 0) mode = none) :
    let w := s.cc.c.ps.s
    let copied := (w.g.fresh, 0)
    let after := { s with cc.c.ps.s := copyWG w source controller }
    effLoop0 after R copied = R.effCtx s.pos.active R.table.n copied
      (effChosen R s.chs s.kicks copied s.dvs (some (spellCopyOrigin w source).original)) := by
  simp only [effLoop0, isCasc, cascKey, spellEffects]
  rw [ordinary]
  simp [copyWG, allowed, found]

/-- The target reader starts from the recorded choices and the source's
target edits as they stood when the copy was created. -/
theorem copied_spell_targets (s : FC) (tgt : (Nat × Nat) → List Tgt) (source : Nat)
    (controller : Option Nat) (o : GO) (choices : Nat × Nat × List Tgt)
    (allowed : stackRestricted s.cc.c.ps.s.g source 1 = false)
    (found : s.cc.c.ps.s.g.objs.find? (fun card => card.p.id == source && card.zone == .stack) = some o)
    (fresh : s.chs.lookup s.cc.c.ps.s.g.fresh = none)
    (recorded : s.chs.lookup (spellCopyOrigin s.cc.c.ps.s source).original = some choices) :
    let w := s.cc.c.ps.s
    let after := { s with cc.c.ps.s := copyWG w source controller }
    tgtC after tgt (w.g.fresh, 0) =
      retgtL ((spellCopyOrigin w source).targetChanges ++ w.g.ext 52) w.g.fresh 0
        ((spellCopyOrigin w source).newTargets.getD choices.2.2) := by
  cases selected : (spellCopyOrigin s.cc.c.ps.s source).newTargets <;>
    simp [tgtC, copyWG, copySpellCastExt, resolvingDelayTag, evokePaidTag, faceDownSpellCopyTag, allowed, found, fresh, recorded, selected]

/-- 202.3e and 707.10: mana value reads a spell copy's inherited
X from the copy's own identity. -/
theorem copied_spell_X (s : WG) (source x mode : Nat) (controller : Option Nat) (o : GO)
    (allowed : stackRestricted s.g source 1 = false)
    (found : s.g.objs.find? (fun card => card.p.id == source && card.zone == .stack) = some o)
    (fresh : (s.g.ext 55).find? (fun row => row.head? == some (s.g.fresh : Int)) = none)
    (record : (s.g.ext 55).find? (fun row => row.head? == some (source : Int)) =
        some [(source : Int), x, mode]) :
    Dig.recordedCastX (copyWG s source controller).g s.g.fresh = some x := by
  simp [Dig.recordedCastX, copyWG, allowed, found, copySpellCastExt, resolvingDelayTag, List.find?_append, fresh, record]

end CR.CovW2_K38

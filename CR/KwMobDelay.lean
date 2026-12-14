import CR.KwTokenLoop
import CR.GameValidAllP2
import CR.GameValidAllP1
/-!
# 702.181a mobilize, the delayed sacrifice, on the loop (R29, GAPS 335)

"Whenever this creature attacks, create N 1/1 red Warrior creature tokens. Those tokens enter tapped
and attacking. Sacrifice them at the beginning of the next end step."

The loop's `EffI.bind` hands the new id to the rest of the effect (610.3), so each token gets its own
delayed triggered ability (603.7a, EffI.delay) made inside the same bind: no list reference is needed.
* `endPat`: "at the beginning of the next end step" = the `Event.begin (stepCode .endStep) _` that the
  loop's `begT` emits (603.2b); duration `.once` (603.7b: it triggers only the next time).
* the trigger refers to the token with the zone it is expected in (603.7c: DOpt.ref = (id, battlefield)),
  so a token that left the battlefield is not found by its effect (`EffI.sacrifice` on a missing
  permanent does nothing: sacZ of an id not on the battlefield, `sac_gone`).
Theorems: mobD_fresh (N new objects), mobD_join (N attacking entries), mobD_dnew (exactly N new
delayed triggers), mobOneD_dt (the one made for a token: once, end-step pattern, ref = that token on
the battlefield, controller and source as given), endPat_end (fires at the end step's beginning,
any active player), endPat_other (no other step).
-/
namespace CR.KwMobDelay
open CR CR.Gm CR.GameValid CR.GameValidAll CR.KwTokenLoop

/-- 603.2b/702.181a: "at the beginning of the next end step" -/
def endPat : Event → Bool
  | .begin st _ => st == stepCode .endStep
  | _ => false

theorem endPat_end (ap : Nat) : endPat (Event.begin (stepCode .endStep) ap) = true := by simp [endPat]

theorem endPat_other (s : Step) (ap : Nat) (h : s ≠ .endStep) : endPat (Event.begin (stepCode s) ap) = false := by
  cases s <;> simp_all [endPat, stepCode]

/-- 513.2: the ordinary trigger batch after the end step has started
contains no matching event unless a new end step actually began. -/
theorem endStep_not_replayed (pre post : Game) (added : List Event)
    (appended : post.evs = pre.evs ++ added)
    (midStep : ∀ e ∈ added, endPat e = false) (event : Event)
    (mem : event ∈ post.evs.drop pre.evs.length ++
      combatHitGroups pre (post.evs.drop pre.evs.length)) : endPat event = false := by
  rw [appended, List.drop_left] at mem
  rcases List.mem_append.mp mem with real | summary
  · exact midStep event real
  · unfold combatHitGroups at summary
    obtain ⟨⟨recipient, controller⟩, _, rfl⟩ := List.mem_map.mp summary
    rfl

/-- 513.2: a delayed end-step trigger checks only the suffix after both
its creation and the start of the current move. -/
theorem delayedEndStep_not_replayed (pre post : Game) (added : List Event) (d : DT)
    (appended : post.evs = pre.evs ++ added) (pattern : d.pat = endPat)
    (midStep : ∀ e ∈ added, endPat e = false) :
    dfire d (devs post pre.evs.length d) = [] := by
  have recent : ∀ e ∈ devs post pre.evs.length d, d.pat e = false := by
    intro e mem
    unfold devs at mem
    let offset := max d.born pre.evs.length - pre.evs.length
    have start : pre.evs.length + offset = max d.born pre.evs.length :=
      Nat.add_sub_of_le (Nat.le_max_right _ _)
    rw [← start, ← List.drop_drop, appended, List.drop_left] at mem
    rw [pattern]
    exact midStep e (List.mem_of_mem_drop mem)
  unfold dfire
  split
  · have filtered : ((devs post pre.evs.length d).filter d.pat) = [] := by
      cases h : (devs post pre.evs.length d).filter d.pat with
      | nil => rfl
      | cons e es =>
        have he : e ∈ (devs post pre.evs.length d).filter d.pat := by simp [h]
        obtain ⟨hm, hp⟩ := List.mem_filter.mp he
        simp [recent e hm] at hp
    simp [filtered]
  · have quiet : (devs post pre.evs.length d).any d.pat = false :=
      List.any_eq_false.mpr fun e mem => by simp [recent e mem]
    simp [quiet]

/-- The same one-shot ability is eligible when it sees the next begin event. -/
theorem delayedEndStep_next (d : DT) (active : Nat) (pattern : d.pat = endPat) :
    dfire d [Event.begin (stepCode .endStep) active] = [⟨d.ctrl, (d.src, 2 * d.k + 2)⟩] := by
  simp [dfire, pattern, endPat_end]

/-- one mobilize token with its own delayed sacrifice trigger (source src's k-th triggered ability,
controlled by ctl), 603.7c: it refers to the token on the battlefield -/
def mobOneD (src ctl k : Nat) (prof : SB.Perm) (kk n : Nat) : EffI :=
  .bind (.token { prof with tapped := true }) (fun x =>
    .seq (.joinAtk x kk n) (.delay src ctl k ⟨.once, some (x, .battlefield)⟩ endPat))

/-- 702.181a mobilize N with the delayed sacrifice -/
def mobD (src ctl k : Nat) (prof : SB.Perm) (kk n : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | m + 1 => .seq (mobOneD src ctl k prof kk n) (mobD src ctl k prof kk n m)

theorem mobOneD_run (src ctl k : Nat) (prof : SB.Perm) (kk n : Nat) (g : Game) :
    (mobOneD src ctl k prof kk n).run g =
      let g1 := create g { prof with tapped := true }
      { g1 with joinAtk := g1.joinAtk ++ [(g.fresh, kk, n)],
                dnew := g1.dnew ++ [{ ctrl := ctl, src := src, k := k, dur := .once, ref := some (g.fresh, .battlefield),
                                      born := g1.evs.length, pat := endPat, tag := g1.cleanups }] } := rfl

/-- THEOREM (702.181a, 603.7a/b/c): the delayed trigger made for the token: once, at the next end
step, controlled by ctl, from src, referring to exactly that token (the next object) on the battlefield -/
theorem mobOneD_dt (src ctl k : Nat) (prof : SB.Perm) (kk n : Nat) (g : Game) :
    ∃ d, ((mobOneD src ctl k prof kk n).run g).dnew = (create g { prof with tapped := true }).dnew ++ [d] ∧
      d.dur = .once ∧ d.pat = endPat ∧ d.ref = some (g.fresh, .battlefield) ∧ d.ctrl = ctl ∧ d.src = src ∧ d.k = k :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- the referred token is that new object: on the battlefield, a token, tapped profile -/
theorem mobOneD_ref_token (prof : SB.Perm) (g : Game) :
    ∃ x ∈ (create g { prof with tapped := true }).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧ x.token = true :=
  ⟨tokE g _, (create_new g _).2.2, tokE_id g _, rfl, rfl⟩

theorem create_dnew (g : Game) (p : SB.Perm) : (create g p).dnew = g.dnew := rfl

/-- THEOREM (702.181a): N new objects -/
theorem mobD_fresh (src ctl k : Nat) (prof : SB.Perm) (kk n : Nat) : ∀ N (g : Game),
    ((mobD src ctl k prof kk n N).run g).fresh = g.fresh + N
  | 0, g => rfl
  | m + 1, g => by
    simp only [mobD, EffI.run]
    rw [mobD_fresh src ctl k prof kk n m, mobOneD_run]; simp [create]; omega

/-- THEOREM (702.181a, 508.4): N attacking entries -/
theorem mobD_join (src ctl k : Nat) (prof : SB.Perm) (kk n : Nat) : ∀ N (g : Game),
    ((mobD src ctl k prof kk n N).run g).joinAtk.length = g.joinAtk.length + N
  | 0, g => rfl
  | m + 1, g => by
    simp only [mobD, EffI.run]
    rw [mobD_join src ctl k prof kk n m, mobOneD_run]; simp [create]; omega

/-- THEOREM (702.181a "sacrifice them"): exactly N delayed triggers, one per token -/
theorem mobD_dnew (src ctl k : Nat) (prof : SB.Perm) (kk n : Nat) : ∀ N (g : Game),
    ((mobD src ctl k prof kk n N).run g).dnew.length = g.dnew.length + N
  | 0, g => rfl
  | m + 1, g => by
    simp only [mobD, EffI.run]
    rw [mobD_dnew src ctl k prof kk n m, mobOneD_run]; simp [create]; omega

/-- the delayed trigger's effect: sacrifice the referred token; if it is no longer on the battlefield
(603.7c: a new object), nothing happens -/
theorem sac_gone (g : Game) (t : Nat) (h : findBf g t = none) : (EffI.sacrifice t).run g = g := by
  simp only [EffI.run, sacZ, h]

end CR.KwMobDelay

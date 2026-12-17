import CR.ReplGame

namespace CR.ReplGame
open CR CR.Gm CR.ReplOne CR.GameValid

/-- The tags recorded by the write-back trace, in the order used. -/
def traceTags (pick : List (Rep REv) → REv → Nat) (fuel : Nat) (rs : List (Rep REv)) (e : REv) :
    List Nat := (traceF pick fuel rs e).map (·.1)

/-- The event reducer's unused rows are exactly the input rows absent from the write-back trace. -/
theorem unused_eq_trace_filter (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) :
    (replaceF pick fuel rs e).2 = rs.filter (fun r => !(traceTags pick fuel rs e).contains r.tag) := by
  have trueFilter (l : List (Rep REv)) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr (by intros; rfl)
  induction fuel generalizing rs e with
  | zero =>
    simp [replaceF, traceTags, traceF, trueFilter]
  | succ n ih =>
    cases hc : cands rs e with
    | nil =>
      simp [replaceF, traceTags, traceF, hc, trueFilter]
    | cons c cs =>
      let r := (c :: cs).getD (pick (c :: cs) e) c
      cases hr : r.rewrite e with
      | none =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = none := hr
        simp only [replaceF, traceTags, traceF, hc, hr', List.map_cons, List.map_nil,
          List.contains_cons, List.contains_nil, Bool.or_false]
        rfl
      | some e' =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e' := hr
        simp only [replaceF, traceTags, traceF, hc, hr', List.map_cons, List.contains_cons, Bool.not_or]
        rw [ih, List.filter_filter]
        apply List.filter_congr
        intro q _
        simp only [traceTags]
        exact Bool.and_comm _ _

/-- Every tag in the trace belonged to an input row. -/
theorem traceTags_mem (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) (tag : Nat) (h : tag ∈ traceTags pick fuel rs e) :
    ∃ row ∈ rs, row.tag = tag := by
  induction fuel generalizing rs e with
  | zero => simp [traceTags, traceF] at h
  | succ n ih =>
    cases hc : cands rs e with
    | nil => simp [traceTags, traceF, hc] at h
    | cons c cs =>
      let row := (c :: cs).getD (pick (c :: cs) e) c
      have hrow : row ∈ rs := cands_sub _ _ _ (by
        rw [hc]
        exact getD_mem _ _ _ (by simp))
      cases hr : row.rewrite e with
      | none =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = none := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.map_nil, List.mem_singleton] at h
        exact ⟨row, hrow, h.symm⟩
      | some e' =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e' := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact ⟨row, hrow, h.symm⟩
        · obtain ⟨r, hm, he⟩ := ih _ _ h
          exact ⟨r, (List.mem_filter.mp hm).1, he⟩

/-- 614.5: the write-back trace never repeats an effect, even if supplied rows repeat a tag. -/
theorem traceTags_nodup (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) : (traceTags pick fuel rs e).Nodup := by
  induction fuel generalizing rs e with
  | zero => simp [traceTags, traceF]
  | succ n ih =>
    cases hc : cands rs e with
    | nil => simp [traceTags, traceF, hc]
    | cons c cs =>
      let row := (c :: cs).getD (pick (c :: cs) e) c
      cases hr : row.rewrite e with
      | none =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = none := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.map_nil]
        simp
      | some e' =>
        have hr' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e' := hr
        simp only [traceTags, traceF, hc, hr', List.map_cons, List.nodup_cons]
        refine ⟨?_, ih _ _⟩
        intro h
        obtain ⟨r, hm, he⟩ := traceTags_mem pick n _ e' row.tag h
        have hf : (r.tag != row.tag) = true := (List.mem_filter.mp hm).2
        simp [he] at hf

/-- The unused rows returned for a game event and the rows its write-back sees come
from the same choice, with each chosen tag absent from the unused result. -/
theorem game_unused_eq_trace_filter (g : Game) (e : REv)
    (ordinary : attractionRule g e = none) :
    (repl (pickG g) (rows g) e).2 =
      (rows g).filter (fun row => !((traceG g e).map (·.1)).contains row.tag) := by
  rw [traceG_ordinary _ _ ordinary]
  exact unused_eq_trace_filter (pickG g) (rows g).length (rows g) e

theorem game_trace_tags_nodup (g : Game) (e : REv) (ordinary : attractionRule g e = none) :
    ((traceG g e).map (·.1)).Nodup := by
  rw [traceG_ordinary _ _ ordinary]
  exact traceTags_nodup (pickG g) (rows g).length (rows g) e

/-- An empty trace means no replacement happened. The converse is intentionally not
expressed by comparing events: a replacement can yield an unchanged event and still be used. -/
theorem empty_trace_unchanged (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) (h : traceTags pick fuel rs e = []) :
    replaceF pick fuel rs e = (some e, rs) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases hc : cands rs e with
    | nil => simp [replaceF, hc]
    | cons c cs =>
      simp only [traceTags, traceF, hc] at h
      split at h <;> simp at h

/-- A prevented, replaced-away, or prohibited event still leaves its replacement trace. -/
theorem cancelled_has_trace (g : Game) (e : REv) (h : replG g e = none) :
    (traceG g e).isEmpty = false := by
  cases found : attractionRule g e with
  | some intrinsic => exact attractionCancellation_trace g e intrinsic found h
  | none =>
    cases htr : traceG g e with
    | nil =>
      have htags : traceTags (pickG g) (rows g).length (rows g) e = [] := by
        unfold traceTags
        rw [← traceG_ordinary _ _ found, htr]
        rfl
      have hu := empty_trace_unchanged (pickG g) (rows g).length (rows g) e htags
      have he : replG g e = some e := by
        rw [replG_ordinary _ _ found]
        exact congrArg Prod.fst hu
      rw [he] at h
      contradiction
    | cons _ _ => rfl

private theorem stored_pairwise (g : Game) : List.Pairwise (fun a b => a.tag ≠ b.tag) (stored g) := by
  let l := g.ext rTag
  have hs : (l.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  have hz : List.Pairwise (fun (a b : List Int × Nat) => a.2 ≠ b.2) l.zipIdx :=
    List.pairwise_map.mp hs
  unfold stored
  refine hz.filterMap _ ?_
  intro a a' h b hb b' hb' he
  cases hpa : parse a.1 <;> cases hp'a : parse a'.1 <;> simp [hpa, hp'a] at hb hb'
  subst b; subst b'
  change 3 * a.2 = 3 * a'.2 at he
  exact h (by omega)

private theorem tag_residues (g : Game) :
    (∀ row ∈ stored g, row.tag % 3 = 0) ∧
    (∀ row ∈ g.objs.map (regRow g), row.tag % 3 = 1) ∧
    (∀ row ∈ g.objs.map shRow, row.tag % 3 = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro row hr
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hr
    cases hpa : parse p.1 <;> simp [hpa] at hp
    subst row
    change (3 * p.2) % 3 = 0
    omega
  · intro row hr
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hr
    change (3 * o.p.id + 1) % 3 = 1
    omega
  · intro row hr
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hr
    change (3 * o.p.id + 2) % 3 = 2
    omega

/-- Stored rows, regeneration rows and shield rows cannot alias. Within each family,
    the tag identifies one row, provided battlefield object ids are unique. -/
theorem rows_tags_nodup (g : Game) (h : (g.objs.map (·.p.id)).Nodup) :
    ((rows g).map (·.tag)).Nodup := by
  change List.Pairwise (fun (a b : Nat) => a ≠ b) ((rows g).map (·.tag))
  rw [List.pairwise_map]
  have ho : List.Pairwise (fun (a b : GO) => a.p.id ≠ b.p.id) g.objs := List.pairwise_map.mp h
  have hr : List.Pairwise (fun a b => a.tag ≠ b.tag) (g.objs.map (regRow g)) :=
    ho.map _ (fun a b hn he => hn (by change 3 * a.p.id + 1 = 3 * b.p.id + 1 at he; omega))
  have hs : List.Pairwise (fun a b => a.tag ≠ b.tag) (g.objs.map shRow) :=
    ho.map _ (fun a b hn he => hn (by change 3 * a.p.id + 2 = 3 * b.p.id + 2 at he; omega))
  obtain ⟨r0, r1, r2⟩ := tag_residues g
  unfold rows derived
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨stored_pairwise g, ⟨hr, hs, ?_⟩, ?_⟩
  · intro a ha b hb he
    have e1 := r1 a ha; have e2 := r2 b hb
    omega
  · intro a ha b hb he
    have e0 := r0 a ha
    rcases List.mem_append.mp hb with hb | hb
    · have e1 := r1 b hb; omega
    · have e2 := r2 b hb; omega

/-- Replay chosen tags against the legal candidates of each replacement step.
An absent outer value means an invalid trace; a present but absent event means cancellation. -/
def replayTrace : List Nat → List (Rep REv) → REv → Option (Option REv)
  | [], _, e => some (some e)
  | tag :: rest, rs, e => do
    let row ← (cands rs e).find? (fun r => r.tag == tag)
    match row.rewrite e with
    | none => if rest.isEmpty then some none else none
    | some e' => replayTrace rest (rs.filter (·.tag != row.tag)) e'

private theorem unique_row : ∀ (rs : List (Rep REv)), (rs.map (·.tag)).Nodup →
    ∀ a ∈ rs, ∀ b ∈ rs, a.tag = b.tag → a = b
  | [], _, a, ha, b, _, _ => by cases ha
  | head :: tail, hd, a, ha, b, hb, h => by
    have ⟨hh, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp ha with hae | hat
    · subst a
      rcases List.mem_cons.mp hb with hbe | hbt
      · exact hbe.symm
      · exact False.elim (hh (List.mem_map.mpr ⟨b, hbt, h.symm⟩))
    · rcases List.mem_cons.mp hb with hbe | hbt
      · subst b
        exact False.elim (hh (List.mem_map.mpr ⟨a, hat, h⟩))
      · exact unique_row tail ht a hat b hbt h

private theorem find_candidate_tag (rs : List (Rep REv)) (e : REv) (row : Rep REv)
    (hd : (rs.map (·.tag)).Nodup) (hr : row ∈ cands rs e) :
    (cands rs e).find? (fun r => r.tag == row.tag) = some row := by
  cases hf : (cands rs e).find? (fun r => r.tag == row.tag) with
  | none =>
    have hfalse := (List.find?_eq_none.mp hf) row hr
    simp at hfalse
  | some other =>
    have hx := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    have eq := unique_row rs hd other (cands_sub _ _ _ hx) row (cands_sub _ _ _ hr) he
    simp [eq]

/-- A trace produced by the chooser recovers exactly the reducer's event outcome. -/
theorem replay_trace_outcome (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (e : REv) (hd : (rs.map (·.tag)).Nodup) :
    replayTrace ((traceF pick fuel rs e).map (·.1)) rs e = some (replaceF pick fuel rs e).1 := by
  induction fuel generalizing rs e with
  | zero => rfl
  | succ n ih =>
    cases hc : cands rs e with
    | nil => simp [traceF, replaceF, hc, replayTrace]
    | cons c cs =>
      let row := (c :: cs).getD (pick (c :: cs) e) c
      have hr : row ∈ cands rs e := by
        rw [hc]
        exact getD_mem _ _ _ (by simp)
      have hf := find_candidate_tag rs e row hd hr
      cases hh : row.rewrite e with
      | none =>
        have hh' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = none := hh
        simp only [traceF, replaceF, hc, hh', List.map_cons, List.map_nil, replayTrace]
        rw [show ((c :: cs).getD (pick (c :: cs) e) c).tag = row.tag from rfl]
        rw [show (c :: cs).find? (fun r => r.tag == row.tag) = some row by simpa only [hc] using hf]
        simp [hh]
      | some e' =>
        have hh' : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e' := hh
        simp only [traceF, replaceF, hc, hh', List.map_cons, replayTrace]
        rw [show ((c :: cs).getD (pick (c :: cs) e) c).tag = row.tag from rfl]
        rw [show (c :: cs).find? (fun r => r.tag == row.tag) = some row by simpa only [hc] using hf]
        simp only [Bind.bind, Option.bind, hh]
        exact ih _ _ (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hd)

/-- On a valid game board, replaying the actual recorded tags certifies the final event
produced by the one replacement step. -/
theorem replay_game_trace (g : Game) (e : REv) (h : (g.objs.map (·.p.id)).Nodup)
    (ordinary : attractionRule g e = none) :
    replayTrace ((traceG g e).map (·.1)) (rows g) e = some (replG g e) := by
  rw [traceG_ordinary _ _ ordinary, replG_ordinary _ _ ordinary]
  exact replay_trace_outcome (pickG g) (rows g).length (rows g) e (rows_tags_nodup g h)

/-- A complete replay ends at a cancellation or at an event with no unused
replacement effect still applicable. -/
def replayComplete (tags : List Nat) (rs : List (Rep REv)) (e : REv) : Option (Option REv) := do
  let outcome ← replayTrace tags rs e
  match outcome with
  | none => some none
  | some out =>
    if (cands (rs.filter (fun row => !tags.contains row.tag)) out).isEmpty
    then some (some out)
    else none

/-- 616.1f: replaying the chosen effects certifies both the outcome and that
processing can stop. -/
theorem replay_game_complete (g : Game) (e : REv) (h : (g.objs.map (·.p.id)).Nodup)
    (ordinary : attractionRule g e = none) :
    replayComplete ((traceG g e).map (·.1)) (rows g) e = some (replG g e) := by
  unfold replayComplete
  rw [replay_game_trace g e h ordinary]
  cases he : replG g e with
  | none => rfl
  | some out =>
    have hu := game_unused_eq_trace_filter g e ordinary
    rw [replG_ordinary _ _ ordinary] at he
    have hs := replace_settled (pickG g) (rows g) e out he
    rw [show replace (pickG g) (rows g) e = repl (pickG g) (rows g) e from rfl, hu] at hs
    have hc : cands ((rows g).filter (fun row => !((traceG g e).map (·.1)).contains row.tag)) out = [] := by
      cases hh : cands ((rows g).filter (fun row => !((traceG g e).map (·.1)).contains row.tag)) out with
      | nil => rfl
      | cons row tail =>
        have hm : row ∈ cands ((rows g).filter (fun row => !((traceG g e).map (·.1)).contains row.tag)) out := by
          rw [hh]
          exact List.mem_cons_self
        unfold cands at hm
        simp only [List.mem_filter] at hm
        exact False.elim (Bool.false_ne_true ((hs row (List.mem_filter.mpr hm.1.1)).symm.trans hm.1.2))
    simp only [Bind.bind, Option.bind, hc, List.isEmpty_nil, ite_true]

theorem costEvent_happens (g : Game) (e out : REv) :
    costEvent g e = .happens out ↔ replG g e = some out := by
  unfold costEvent
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

theorem costEvent_prohibited (g : Game) (e : REv) :
    costEvent g e = .prohibited ↔
      replG g e = none ∧ ∃ tag before after, (traceG g e).getLast? = some (tag, before, after) ∧
        tag % 3 = 0 ∧ ((g.ext rTag)[tag / 3]?.bind parse).any (·.act == 11) = true := by
  unfold costEvent
  cases he : replG g e with
  | some _ => simp
  | none =>
    cases ht : (traceG g e).getLast? with
    | none => simp
    | some row =>
      rcases row with ⟨tag, before, after⟩
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro h
        exact ⟨tag, before, after, ⟨rfl, rfl, rfl⟩, by split at h <;> simp_all⟩
      · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩
        simp [h.1, h.2]

/-- The same suppressed tap counts differently when a prohibition is the row that stops it. -/
theorem tap_cost_disposition :
    let g : Nat → Game := fun act =>
      { objs := [], pls := [], ext := fun k =>
        if k = rTag then [[-1, 0, 11, -1, -1, -1, (act : Int), 0, 0, -1, 0]] else [] }
    costEvent (g 0) (.tap 1 true) = .replaced ∧
      costEvent (g 11) (.tap 1 true) = .prohibited := by
  exact ⟨rfl, rfl⟩

/-- 614.11a: a sequence of draws reads replacement rows afresh from the state
left by the previous draw, including any replacement action and row write-back. -/
theorem draw_sequence (pl : Nat) (n : Nat) (g : Game) :
    (replT (rep (.draw pl) n)).run g =
      (List.replicate n ()).foldl (fun state _ => (replT (.draw pl)).run state) g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [rep, replT, EffI.run, List.replicate_succ, List.foldl_cons]
    exact ih _

/-- 121.2a and 616.1g: resolve the count and consume its replacement
rows before any individual draw considers its own replacements. -/
theorem draw_batch_before_draws (player requested : Nat) (g : Game)
    (multiple : 2 ≤ requested) :
    (replT (drawBatchE player requested)).run g =
      (replT (rep (.draw player) (drawBatchCount player requested g))).run
        (wbG (traceG g (.drawBatch player requested)) g) := by
  unfold drawBatchE
  rw [if_neg (Nat.not_lt.mpr multiple)]
  rfl

/-- 615.9: when the chosen source's current properties fail the recheck,
the shield cannot enter the replacement trace for the damage event. -/
theorem chosenShield_mismatch_kept (g : Game) (r : RRow) (tag source : Nat) (p : Prim)
    (kind : r.pat = 17 ∨ r.pat = 18)
    (miss : chosenShieldSource g r source = false) :
    (rowRep g tag r).applies (.prim source p) = false := by
  rcases kind with h | h <;> cases p <;>
    simp [rowRep, pmatchG, pmatch, h, miss]

/-- If a row replaces the first draw with a different action, the continuation
sees that action's post-state, not the state before the replacement. -/
theorem draw_replacement_before_next (pl : Nat) (g : Game) (next : EffI) (outcome : REv)
    (hr : replG g (.draw pl) = some outcome) (hd : enc outcome ≠ enc (.draw pl)) :
    (replT (.seq (.draw pl) next)).run g =
      (replT next).run ((dkG (fun i z => .move i z) (fun _ => .draw pl) outcome).run
        (wbF (fun _ => some (.draw pl)) g)) := by
  change (replT next).run ((evT (fun _ => some (.draw pl))
    (dkG (fun i z => .move i z) (fun _ => .draw pl)) (.draw pl)).run g) = _
  rw [evT_run]
  simp only [hr, hd, ite_false]

/-- 615.2 and 609.7: a row which applies to an object-damage event has to match
its damage source, separately from its recipient. -/
theorem object_damage_matches_source (g : Game) (tag : Nat) (r : RRow) (source target amount : Nat)
    (h : (rowRep g tag r).applies (.prim source (.dmg target amount)) = true) :
    flt r.b source = true := by
  by_cases matching : flt r.b source = true
  · exact matching
  · simp [rowRep, pmatchG, pmatch, matching] at h

/-- The same source filter applies to damage dealt to a player, including combat damage. -/
theorem player_damage_matches_source (g : Game) (tag : Nat) (r : RRow) (source target amount : Nat)
    (combat : Bool) (h : (rowRep g tag r).applies (.prim source (.dmgPl target amount combat)) = true) :
    flt r.b source = true := by
  by_cases matching : flt r.b source = true
  · exact matching
  · simp [rowRep, pmatchG, pmatch, matching] at h

private theorem rep_token_run (p : SB.Perm) (n : Nat) (g : Game) :
    (rep (.token p) n).run g = createN p n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => exact ih (create g p)

/-- 616.1g and 701.7b: the creation result fixes the count before
any of the surviving tokens is evaluated for entry replacements. -/
theorem token_creation_resolved (p : SB.Perm) (g : Game) :
    (replT (.token p)).run g = createN p (tokenReplacementCount p g) (tokenCreationWriteBack p g) := by
  exact rep_token_run _ _ _

theorem token_creation_before_entry (p : SB.Perm) (g : Game) (n : Nat)
    (present : creationOwnerLeft g p.ctrl = false)
    (h : replG (tokenCreationView g p) (.create p.ctrl 1) = some (.create p.ctrl n)) :
    (replT (.token p)).run g = createN p n (tokenCreationWriteBack p g) := by
  rw [token_creation_resolved]
  simp [tokenReplacementCount, present, h]

/-- The first token's entry reader uses the creation write-back. -/
theorem token_first_entry_after_replacement (p : SB.Perm) (g : Game) (n : Nat)
    (present : creationOwnerLeft g p.ctrl = false)
    (h : replG (tokenCreationView g p) (.create p.ctrl 1) = some (.create p.ctrl (n + 1))) :
    (replT (.token p)).run g = createN p n (create (tokenCreationWriteBack p g) p) :=
  token_creation_before_entry p g (n + 1) present h

/-- 800.4d: no token or replacement write-back is produced for
an owner who has already left the game. -/
theorem departed_token_owner (p : SB.Perm) (g : Game) (departed : creationOwnerLeft g p.ctrl = true) :
    (replT (.token p)).run g = g := by
  rw [token_creation_resolved]
  simp [tokenReplacementCount, tokenCreationWriteBack, departed, createN]

private theorem row_create_result (g : Game) (r : Rep REv) (hr : r ∈ rows g)
    (pl n : Nat) (out : REv) (h : r.rewrite (.create pl n) = some out) :
    ∃ k, out = .create pl k := by
  simp only [rows, derived, List.mem_append, stored, List.mem_filterMap] at hr
  rcases hr with hs | hd | hd
  · obtain ⟨pos, _, hr⟩ := hs
    cases hp : parse pos.1 with
    | none => simp [hp] at hr
    | some row =>
      simp only [hp, Option.map_some, Option.some.injEq] at hr
      subst r
      change rwT row (.create pl n) = some out at h
      unfold rwT at h
      split at h
      · exact ⟨n, (Option.some.inj h).symm⟩
      · unfold rw at h
        split at h <;> try contradiction <;> subst_vars
        · rename_i p n' _ heq
          cases heq
          dsimp only at h
          split at h
          · contradiction
          · exact ⟨_, (Option.some.inj h).symm⟩
        · exact ⟨n, (Option.some.inj h).symm⟩
  · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hd
    exact ⟨n, (Option.some.inj h).symm⟩
  · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hd
    exact ⟨n, (Option.some.inj h).symm⟩

private theorem replace_create_result (g : Game) (pl : Nat)
    (pick : List (Rep REv) → REv → Nat) (fuel : Nat)
    (rs : List (Rep REv)) (hrs : ∀ r ∈ rs, r ∈ rows g) (n : Nat)
    (out : REv) (h : (replaceF pick fuel rs (.create pl n)).1 = some out) :
    ∃ k, out = .create pl k := by
  induction fuel generalizing rs n with
  | zero => exact ⟨n, (Option.some.inj h).symm⟩
  | succ fuel ih =>
    cases hc : cands rs (.create pl n) with
    | nil =>
      simp only [replaceF, hc] at h
      exact ⟨n, (Option.some.inj h).symm⟩
    | cons c cs =>
      let r := (c :: cs).getD (pick (c :: cs) (.create pl n)) c
      have hcand : r ∈ cands rs (.create pl n) := by
        rw [hc]
        exact getD_mem _ _ _ (by simp)
      have hmem := cands_sub _ _ _ hcand
      cases hw : r.rewrite (.create pl n) with
      | none =>
        have hw' : ((c :: cs).getD (pick (c :: cs) (.create pl n)) c).rewrite (.create pl n) = none := hw
        simp only [replaceF, hc, hw'] at h
        cases h
      | some next =>
        have hw' : ((c :: cs).getD (pick (c :: cs) (.create pl n)) c).rewrite (.create pl n) = some next := hw
        simp only [replaceF, hc, hw'] at h
        obtain ⟨k, rfl⟩ := row_create_result g r (hrs r hmem) pl n next hw
        exact ih (rs.filter (·.tag != r.tag))
          (fun x hx => hrs x (List.mem_filter.mp hx).1) k h

/-- The built-in replacement rows can change the token count or cancel creation.
A surviving creation event retains its original recipient. -/
theorem create_replacement_result (g : Game) (pl n : Nat) (out : REv)
    (h : replG g (.create pl n) = some out) : ∃ k, out = .create pl k :=
  replace_create_result g pl (pickG g) (rows g).length (rows g) (fun _ hr => hr) n out h

/-- Replacement write-back does not consume IDs. Only tokens that
survive the creation replacement allocate identities. -/
theorem token_creation_resolved_fresh (p : SB.Perm) (g : Game) :
    ((replT (.token p)).run g).fresh = g.fresh + tokenReplacementCount p g := by
  rw [token_creation_resolved, createN_fresh]
  have same : (tokenCreationWriteBack p g).fresh = g.fresh := by
    unfold tokenCreationWriteBack
    split
    · rfl
    · unfold wbG; split <;> rfl
  rw [same]

/-- 616.1g and 701.36a: select the token template before the replacement
writes back. Every surviving token uses that template. -/
theorem token_template_read_once (pick : Game → Option SB.Perm) (g : Game) :
    (replT (.tokenOf pick)).run g =
      match pick g with
      | none => g
      | some p => if p.nonperm then g else (replT (.token p)).run g := by
  cases hp : pick g
  · simp [replT, EffI.run, hp]
  · rename_i p
    cases h : p.nonperm <;> simp [replT, EffI.run, hp, h]

/-- 111.5: copying an instant or sorcery as a token performs no creation
event and consumes no replacement effects. -/
theorem token_copy_nonpermanent (pick : Game → Option SB.Perm) (g : Game) (p : SB.Perm)
    (hp : pick g = some p) (hn : p.nonperm = true) : (replT (.tokenOf pick)).run g = g := by
  simp [token_template_read_once, hp, hn]

/-- 810.9g–h: a live life prohibition aimed at a configured teammate
applies to this player's gain or loss of the same kind. -/
theorem life_prohibition_teammate (g : Game) (tag : Nat) (r : RRow)
    (src p teammate : Nat) (d : Int) (hs : shared g = true)
    (hact : r.act = 11) (ha : r.a = (teammate : Int)) (hv : teammate < g.pls.length)
    (ht : teamOf g teammate = teamOf g p) (hl : alive g r = true)
    (hm : pmatch { r with a := -1 } (.prim src (.life p d)) = true) :
    (rowRep g tag r).applies (.prim src (.life p d)) = true := by
  simp [rowRep, pmatchG, hs, hact, ha, hv, ht, hl, preventionInRange, prevK, isDmg, redirOK]
  exact Or.inr (by simpa only [hact] using hm)

/-- A life prohibition aimed at a different team uses its ordinary player filter. -/
theorem life_prohibition_other_team (g : Game) (r : RRow) (src p : Nat) (d : Int)
    (ht : teamOf g r.a.toNat ≠ teamOf g p) :
    pmatchG g r (.prim src (.life p d)) = pmatch r (.prim src (.life p d)) := by
  simp [pmatchG, ht]

/-- 810.10c: a prohibition applies to all players sharing the named
player's poison pool. -/
theorem poison_prohibition_teammate (g : Game) (tag : Nat) (r : RRow)
    (src p teammate n : Nat) (hs : sharedPoison g = true)
    (pat : r.pat = 20) (act : r.act = 11) (target : r.a = (teammate : Int))
    (seated : teammate < g.pls.length) (mates : teamOf g teammate = teamOf g p)
    (active : alive g r = true) (positive : n ≠ 0) :
    (rowRep g tag r).applies (.prim src (.poison p n)) = true := by
  simp [rowRep, pmatchG, pmatch, flt, nullP, hs, pat, act, target, seated, mates,
    active, positive, preventionInRange, prevK, isDmg, redirOK]

private def protectedPoisonPool : Game :=
  let player : SB.Pl := { life := 15, poison := 0, drewEmpty := false, lost := false }
  { objs := [], pls := List.replicate 4 player
    team := some (fun seat => seat / 2), tshare := true
    ext := fun tag => if tag = rTag then [[-1, 0, 20, 0, -1, -1, 11, 0, 0, -1, 0]] else [] }

example :
    let g := (replT (.prims 0 [.poison 1 2, .poison 3 4])).run protectedPoisonPool
    (poisonV g 1, poisonV g 3) = (0, 4) := by decide

end CR.ReplGame
